(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: a snapshot is the image (design/LANGUAGE.md T7).  encode_image writes
  the whole image, suspended strands and their frames included, as bytes;
  decode_image reads it back.  Values use the wire codec; code, patterns
  and types are text, read back by the parser.

  The decoder threads (remaining characters, ok): a failed read clears ok
  and empties the rest, so no reader needs a case on failure.
*)
Theory resSnap
Ancestors
  mlstring integer resBase resSyntax resText resCodec
Libs
  preamble

(* ---- writing ---- *)

Definition e_list_def:
  e_list f xs = enc_num (LENGTH xs) ++ FLAT (MAP f xs)
End

Definition e_bool_def:
  e_bool b = [if b then CHR 1 else CHR 0]
End

Definition e_exp_def:
  e_exp e = enc_str (pp 0 e)
End

Definition e_pat_def:
  e_pat p = e_exp (EFn p (ENode NTup []))
End

Definition e_arms_def:
  e_arms arms = e_exp (ECase (EVar «_») arms)
End

Definition e_ty_def:
  e_ty t = enc_str (pp_ty 0 t)
End

Definition e_env_def:
  e_env env = e_list (λ(n, v). enc_str n ++ enc_v v) env
End

Definition e_opt_def:
  e_opt f x = case x of NONE => [CHR 0] | SOME y => CHR 1 :: f y
End

Definition e_int_def:
  e_int (i:int) = (if ilt i 0 then CHR 1 else CHR 0) :: enc_num (i2n i)
End

Definition blank_def:
  blank = EVar «_»
End

Definition e_frame_def:
  e_frame f =
    case f of
      FList kd vs env es =>
        (case kd of
           KNode tag =>
             CHR 0 :: (e_list enc_v vs ++ e_env env ++ e_exp (ENode tag (MAP (λv. blank) vs ++ [blank] ++ es)))
         | KQuote q =>
             CHR 1 :: (e_list enc_v vs ++ e_env env ++ e_exp q ++ e_list e_exp es))
    | FLet env p b => CHR 2 :: (e_env env ++ e_pat p ++ e_exp b)
    | FCase env arms => CHR 3 :: (e_env env ++ e_arms arms)
    | FHandle env arms => CHR 4 :: (e_env env ++ e_arms arms)
End

Definition e_ctl_def:
  e_ctl c =
    case c of
      CExp env e => CHR 0 :: (e_env env ++ e_exp e)
    | CVal v => CHR 1 :: enc_v v
    | CRaise v => CHR 2 :: enc_v v
End

Definition e_msg_def:
  e_msg m = case m of Msg t sel arg slot => enc_v t ++ enc_str sel ++ enc_v arg ++ e_opt enc_v slot
End

Definition e_strand_def:
  e_strand st =
    enc_num st.sobj ++ e_ctl st.sctl ++ e_list e_frame st.sstk ++ e_opt enc_v st.sslot ++
    e_env st.sflds ++ e_list e_msg st.souts ++ enc_str st.shand ++ e_int st.stag ++ enc_num st.slbl
End

Definition e_box_def:
  e_box b =
    case b of
      BCall f sel arg slot => CHR 0 :: (enc_num f ++ enc_str sel ++ enc_v arg ++ e_opt enc_v slot)
    | BResume q v r => CHR 1 :: (enc_num q ++ enc_v v ++ e_bool r)
    | BRun e => CHR 2 :: e_exp e
End

Definition e_obj_def:
  e_obj (n, o) =
    enc_num n ++ enc_str o.ocls ++ e_list e_exp o.omems ++ e_env o.oflds ++ e_list e_box o.obox ++
    e_bool o.obusy ++ e_bool o.olive ++ enc_num o.oface
End

Definition e_fk_def:
  e_fk k =
    case k of
      KObj => [CHR 0]
    | KMeta => [CHR 1]
    | KSlot q => CHR 2 :: enc_num q
    | KRev t => CHR 3 :: enc_num t
    | KCtl => [CHR 4]
    | KKern => [CHR 5]
End

Definition e_facet_def:
  e_facet (n, fc) =
    enc_num n ++ enc_num fc.fobj ++ e_fk fc.fkd ++ e_bool fc.fall ++ e_list enc_str fc.fallow ++
    e_int fc.ftag ++ enc_num fc.fepoch ++ e_bool fc.flive ++ e_opt enc_num fc.fparent ++
    e_bool fc.fonce ++ enc_str fc.fiface ++ e_bool fc.fgone
End

Definition e_pend_def:
  e_pend (q, pd) =
    enc_num q ++
    (case pd of
       Waiting st ty lbl => CHR 0 :: (e_strand st ++ e_ty ty ++ enc_num lbl)
     | Parked st ty lbl v r => CHR 1 :: (e_strand st ++ e_ty ty ++ enc_num lbl ++ enc_v v ++ e_bool r)
     | AtHole st h => CHR 2 :: (e_strand st ++ enc_str h)
     | NoArm st v => CHR 3 :: (e_strand st ++ enc_v v))
End

Definition e_vn_def:
  e_vn (v, n) = enc_vid v ++ enc_num n
End

Definition e_frame_out_def:
  e_frame_out (d, b) = enc_vid d ++ enc_str b
End

Definition encode_image_def:
  encode_image img =
    implode
      (enc_vid img.ivat ++ e_bool img.iborn ++ e_list e_msg img.ihold ++ enc_num img.icol ++
       e_list e_exp img.idecls ++ e_list e_obj img.iobjs ++ e_list e_facet img.ifacets ++
       e_list e_strand img.irun ++ e_list e_pend img.ipend ++ enc_num img.inext ++
       e_list e_vn img.isend ++ e_list e_vn img.irecv ++
       e_list (λ(k, ps). e_vn k ++ e_list (λ(i, s). enc_num i ++ enc_str s) ps) img.iparts ++
       e_list (λ(k, s). e_vn k ++ enc_str s) img.iwhole ++
       e_bool img.ispec ++ e_list e_frame_out img.iheld ++ e_bool img.ipoked ++
       e_list e_msg img.ilocal ++ enc_num img.iturn ++ e_list enc_str img.ifaults ++
       e_list enc_str img.ihist ++ enc_str img.ibase ++ e_bool img.irep ++ enc_vid img.ialias ++
       e_list (λ(i, s). enc_num i ++ enc_str s) img.ictl ++ enc_num img.ictln ++
       e_list (λ(a, b). enc_vid a ++ enc_vid b) img.ipeers ++ enc_num img.ifloor ++
       e_list (λ(f, ep). enc_num f ++ enc_num ep) img.iused ++ e_list enc_v img.iopen ++
       e_list e_frame_out img.ispool ++ e_list e_vn img.ipsend ++ e_list e_vn img.iprecv ++
       e_bool img.ibroken ++ enc_num img.iage ++ e_list enc_str img.iearly ++
       e_list (λ(a, b). enc_vid a ++ enc_vid b) img.iwant ++ e_list e_vn img.inotes ++ e_bool img.isolo)
End

(* ---- reading ---- *)

Definition d_fail_def:
  d_fail = (([] : char list), F)
End

Definition d_num_def:
  d_num (cs, ok) =
    case dec_num cs of
      SOME (n, r) => (n, (r, ok))
    | NONE => (0, d_fail)
End

Definition d_byte_def:
  d_byte (cs, ok) =
    case cs of
      [] => (0, d_fail)
    | (c::r) => (ORD c, (r, ok))
End

Definition d_bool_def:
  d_bool s = (let (b, s1) = d_byte s in (b = 1, s1))
End

Definition d_str_def:
  d_str (cs, ok) =
    case dec_str cs of
      SOME (x, r) => (x, (r, ok))
    | NONE => («», d_fail)
End

Definition d_vid_def:
  d_vid (cs, ok) =
    case dec_vid cs of
      SOME (x, r) => (x, (r, ok))
    | NONE => ([], d_fail)
End

Definition d_v_def:
  d_v (cs, ok) =
    case dec_v (dfuel cs) cs of
      SOME (x, r) => (x, (r, ok))
    | NONE => (VTup [], d_fail)
End

Definition d_int_def:
  d_int s =
    let (sg, s1) = d_byte s in
    let (n, s2) = d_num s1 in ((if sg = 1 then isub 0 (n2i n) else n2i n), s2)
End

Definition d_rep_def:
  (d_rep f 0 s = ([], s)) ∧
  (d_rep f (SUC k) s =
     let (x, s1) = f s in
     let (xs, s2) = d_rep f k s1 in (x::xs, s2))
End

Definition d_list_def:
  d_list f s =
    let (n, s1) = d_num s in
      if LENGTH (FST s1) < n then ([], d_fail) else d_rep f n s1
End

Definition d_opt_def:
  d_opt f s =
    let (b, s1) = d_byte s in
      if b = 1 then (let (x, s2) = f s1 in (SOME x, s2)) else (NONE, s1)
End

Definition d_exp_def:
  d_exp s =
    let (t, s1) = d_str s in
    let (e, err) = parse_exp t in
      if err = «» then (e, s1) else (ENode NTup [], d_fail)
End

Definition d_pat_def:
  d_pat s =
    let (e, s1) = d_exp s in
      (case e of EFn p b => (p, s1) | _ => (PWild, d_fail))
End

Definition d_arms_def:
  d_arms s =
    let (e, s1) = d_exp s in
      (case e of ECase x arms => (arms, s1) | _ => ([], d_fail))
End

Definition d_ty_def:
  d_ty s =
    let (t, s1) = d_str s in
    let (ty, err) = parse_ty t in
      if err = «» then (ty, s1) else (TyTup [], d_fail)
End

Definition d_pair_str_v_def:
  d_pair_str_v s =
    let (n, s1) = d_str s in
    let (v, s2) = d_v s1 in ((n, v), s2)
End

Definition d_env_def:
  d_env s = d_list d_pair_str_v s
End

Definition d_frame_def:
  d_frame s =
    let (k, s1) = d_byte s in
      if k = 0 then
        (let (vs, s2) = d_list d_v s1 in
         let (env, s3) = d_env s2 in
         let (e, s4) = d_exp s3 in
           (case e of
              ENode tag es => (FList (KNode tag) vs env (DROP (LENGTH vs + 1) es), s4)
            | _ => (FCase [] [], d_fail)))
      else if k = 1 then
        (let (vs, s2) = d_list d_v s1 in
         let (env, s3) = d_env s2 in
         let (q, s4) = d_exp s3 in
         let (es, s5) = d_list d_exp s4 in (FList (KQuote q) vs env es, s5))
      else if k = 2 then
        (let (env, s2) = d_env s1 in
         let (p, s3) = d_pat s2 in
         let (b, s4) = d_exp s3 in (FLet env p b, s4))
      else if k = 3 then
        (let (env, s2) = d_env s1 in
         let (arms, s3) = d_arms s2 in (FCase env arms, s3))
      else
        (let (env, s2) = d_env s1 in
         let (arms, s3) = d_arms s2 in (FHandle env arms, s3))
End

Definition d_ctl_def:
  d_ctl s =
    let (k, s1) = d_byte s in
      if k = 0 then
        (let (env, s2) = d_env s1 in
         let (e, s3) = d_exp s2 in (CExp env e, s3))
      else if k = 1 then (let (v, s2) = d_v s1 in (CVal v, s2))
      else (let (v, s2) = d_v s1 in (CRaise v, s2))
End

Definition d_msg_def:
  d_msg s =
    let (t, s1) = d_v s in
    let (sel, s2) = d_str s1 in
    let (arg, s3) = d_v s2 in
    let (slot, s4) = d_opt d_v s3 in (Msg t sel arg slot, s4)
End

Definition d_strand_def:
  d_strand s =
    let (n, s1) = d_num s in
    let (c, s2) = d_ctl s1 in
    let (stk, s3) = d_list d_frame s2 in
    let (slot, s4) = d_opt d_v s3 in
    let (flds, s5) = d_env s4 in
    let (outs, s6) = d_list d_msg s5 in
    let (hand, s7) = d_str s6 in
    let (tg, s8) = d_int s7 in
    let (lbl, s9) = d_num s8 in
      (<| sobj := n; sctl := c; sstk := stk; sslot := slot; sflds := flds; souts := outs;
          shand := hand; stag := tg; slbl := lbl |>, s9)
End

Definition d_box_def:
  d_box s =
    let (k, s1) = d_byte s in
      if k = 0 then
        (let (f, s2) = d_num s1 in
         let (sel, s3) = d_str s2 in
         let (arg, s4) = d_v s3 in
         let (slot, s5) = d_opt d_v s4 in (BCall f sel arg slot, s5))
      else if k = 1 then
        (let (q, s2) = d_num s1 in
         let (v, s3) = d_v s2 in
         let (r, s4) = d_bool s3 in (BResume q v r, s4))
      else (let (e, s2) = d_exp s1 in (BRun e, s2))
End

Definition d_obj_def:
  d_obj s =
    let (n, s1) = d_num s in
    let (cls, s2) = d_str s1 in
    let (ms, s3) = d_list d_exp s2 in
    let (flds, s4) = d_env s3 in
    let (box, s5) = d_list d_box s4 in
    let (busy, s6) = d_bool s5 in
    let (live, s7) = d_bool s6 in
    let (face, s8) = d_num s7 in
      ((n, <| ocls := cls; omems := ms; oflds := flds; obox := box; obusy := busy;
              olive := live; oface := face |>), s8)
End

Definition d_fk_def:
  d_fk s =
    let (k, s1) = d_byte s in
      if k = 0 then (KObj, s1)
      else if k = 1 then (KMeta, s1)
      else if k = 2 then (let (q, s2) = d_num s1 in (KSlot q, s2))
      else if k = 3 then (let (t, s2) = d_num s1 in (KRev t, s2))
      else if k = 5 then (KKern, s1)
      else (KCtl, s1)
End

Definition d_facet_def:
  d_facet s =
    let (n, s1) = d_num s in
    let (ob, s2) = d_num s1 in
    let (kd, s3) = d_fk s2 in
    let (al, s4) = d_bool s3 in
    let (allow, s5) = d_list d_str s4 in
    let (tg, s6) = d_int s5 in
    let (ep, s7) = d_num s6 in
    let (live, s8) = d_bool s7 in
    let (par, s9) = d_opt d_num s8 in
    let (once, s10) = d_bool s9 in
    let (ifc, s11) = d_str s10 in
    let (gone, s12) = d_bool s11 in
      ((n, <| fobj := ob; fkd := kd; fall := al; fallow := allow; ftag := tg; fepoch := ep;
              flive := live; fparent := par; fonce := once; fiface := ifc; fgone := gone |>), s12)
End

Definition d_pend_def:
  d_pend s =
    let (q, s1) = d_num s in
    let (k, s2) = d_byte s1 in
    let (st, s3) = d_strand s2 in
      if k = 0 then
        (let (ty, s4) = d_ty s3 in
         let (lbl, s5) = d_num s4 in ((q, Waiting st ty lbl), s5))
      else if k = 1 then
        (let (ty, s4) = d_ty s3 in
         let (lbl, s5) = d_num s4 in
         let (v, s6) = d_v s5 in
         let (r, s7) = d_bool s6 in ((q, Parked st ty lbl v r), s7))
      else if k = 2 then (let (h, s4) = d_str s3 in ((q, AtHole st h), s4))
      else (let (v, s4) = d_v s3 in ((q, NoArm st v), s4))
End

Definition d_vn_def:
  d_vn s =
    let (v, s1) = d_vid s in
    let (n, s2) = d_num s1 in ((v, n), s2)
End

Definition d_part_def:
  d_part s =
    let (i, s1) = d_num s in
    let (x, s2) = d_str s1 in ((i, x), s2)
End

Definition d_parts_def:
  d_parts s =
    let (k, s1) = d_vn s in
    let (ps, s2) = d_list d_part s1 in ((k, ps), s2)
End

Definition d_whole_def:
  d_whole s =
    let (k, s1) = d_vn s in
    let (x, s2) = d_str s1 in ((k, x), s2)
End

Definition d_frame_out_def:
  d_frame_out s =
    let (d, s1) = d_vid s in
    let (b, s2) = d_str s1 in ((d, b), s2)
End

Definition d_vv_def:
  d_vv s =
    let (a, s1) = d_vid s in
    let (b, s2) = d_vid s1 in ((a, b), s2)
End

Definition d_nn_def:
  d_nn s =
    let (a, s1) = d_num s in
    let (b, s2) = d_num s1 in ((a, b), s2)
End

Definition decode_image_def:
  decode_image x =
    let s0 = (explode x, T) in
    let (vat, s1) = d_vid s0 in
    let (born, s2) = d_bool s1 in
    let (hold, s3) = d_list d_msg s2 in
    let (col, s4) = d_num s3 in
    let (decls, s5) = d_list d_exp s4 in
    let (objs, s6) = d_list d_obj s5 in
    let (facets, s7) = d_list d_facet s6 in
    let (runs, s8) = d_list d_strand s7 in
    let (pend, s9) = d_list d_pend s8 in
    let (nxt, s10) = d_num s9 in
    let (snd1, s11) = d_list d_vn s10 in
    let (rcv, s12) = d_list d_vn s11 in
    let (parts, s13) = d_list d_parts s12 in
    let (whole, s14) = d_list d_whole s13 in
    let (spec, s15) = d_bool s14 in
    let (held, s16) = d_list d_frame_out s15 in
    let (poked, s17) = d_bool s16 in
    let (loc, s18) = d_list d_msg s17 in
    let (turn, s19) = d_num s18 in
    let (faults, s20a) = d_list d_str s19 in
    let (hist, s20b) = d_list d_str s20a in
    let (base, s20c) = d_str s20b in
    let (rep, s20d) = d_bool s20c in
    let (alias, s20e) = d_vid s20d in
    let (cq, s20f) = d_list d_part s20e in
    let (cn, s21) = d_num s20f in
    let (peers, s22) = d_list d_vv s21 in
    let (floor, s23) = d_num s22 in
    let (used, s24) = d_list d_nn s23 in
    let (opn, s25) = d_list d_v s24 in
    let (spool, s26) = d_list d_frame_out s25 in
    let (psend, s27) = d_list d_vn s26 in
    let (precv, s28) = d_list d_vn s27 in
    let (broken, s29) = d_bool s28 in
    let (age, s30) = d_num s29 in
    let (early, s31) = d_list d_str s30 in
    let (want, s32) = d_list d_vv s31 in
    let (notes, s33) = d_list d_vn s32 in
    let (solo, s20) = d_bool s33 in
      if SND s20 ∧ NULL (FST s20) then
        SOME <| ivat := vat; iborn := born; ihold := hold; icol := col; idecls := decls;
                iobjs := objs; ifacets := facets; irun := runs; ipend := pend; inext := nxt;
                isend := snd1; irecv := rcv; iparts := parts; iwhole := whole; ispec := spec;
                iheld := held; ipoked := poked; ilocal := loc; iout := []; iturn := turn;
                ifaults := faults; ihist := hist; ibase := base; irep := rep; ialias := alias;
                ictl := cq; ictln := cn; ipeers := peers; ifloor := floor; iused := used;
                iopen := opn; ispool := spool; ipsend := psend; iprecv := precv;
                ibroken := broken; iage := age; iearly := early; iwant := want; inotes := notes; isolo := solo |>
      else NONE
End
