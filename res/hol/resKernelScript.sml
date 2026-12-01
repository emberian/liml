(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the runtime around the evaluator, and the turn function
  (design/LANGUAGE.md sections 6.2 to 7, design/PROTOCOL.md sections 3 to 8).

    rturn : image -> mlstring -> image # mlstring list

  is the function host_prog hosts.  Everything a program cannot leave out is
  here and nowhere else: segments are atomic (commit / abort), sends go only
  through `send`, a value reaches a strand only through `accept` (typed),
  facets are checked on every delivery, world-bound frames are held in a
  branch (hold_world), every frame carries the image's colour (stamp), and a
  turn does at most `slice` transitions (run).
*)
Theory resKernel
Ancestors
  mlstring integer resBase resSyntax resText resCodec resExt resCheck resMachine resSnap
Libs
  preamble

(* ---- sending ---- *)

Definition out_frame_def:
  out_frame img dest body = (img with iout := (dest, body) :: img.iout)
End

Definition emit_parts_def:
  (emit_parts img vat (s:num) (i:num) (n:num) [] = img) ∧
  (emit_parts img vat s i n (c::cs) =
     emit_parts (out_frame img vat (implode (enc_num s ++ enc_num i ++ enc_num n ++ c)))
                vat s (i + 1) n cs)
End

(* a message to another vat: the next stream number to it, cut into frames *)
Definition emit_remote_def:
  emit_remote img vat payload =
    let s = (case ALOOKUP img.isend vat of SOME x => x | NONE => 0) in
    let cs = chunks (LENGTH payload) frame_max payload in
      emit_parts (img with isend := aupd vat (s + 1) img.isend) vat s 0 (LENGTH cs) cs
End

(* the only way a message leaves a strand or the kernel *)
Definition send_def:
  send img m =
    case m of
      Msg t sel arg slot =>
        (case t of
           VRef vat f ep ifc =>
             if vat = img.ivat ∨ (¬NULL img.ialias ∧ vat = img.ialias) then
               (img with ilocal := img.ilocal ++ [m])
             else if NULL vat then
               (* a device of the outside world: port f, the bytes of the command *)
               (case arg of
                  VStr b => out_frame img [] (implode (CHR (f MOD 256) :: explode b))
                | _ => img)
             else if img.ispec ∧ ¬NULL img.ialias ∧ sel ≠ «resolve» ∧ sel ≠ «refuse» then
               (* a fork answers who asks it and keeps everything else it would send *)
               (img with iheld := img.iheld ++ [(vat, implode (enc_msg f ep sel arg slot))])
             else emit_remote img vat (enc_msg f ep sel arg slot)
         | _ => img)
End

Definition refuse_def:
  refuse img slot r = case slot of NONE => img | SOME s => send img (Msg s «refuse» r NONE)
End

Definition reply_def:
  reply img slot v = case slot of NONE => img | SOME s => send img (Msg s «resolve» v NONE)
End

Definition dead_def:
  dead = VCon «Dead» []
End

(* ---- objects, strands, segments ---- *)

Definition strand0_def:
  strand0 (n:num) =
    <| sobj := n; sctl := CVal vunit; sstk := []; sslot := NONE; sflds := []; souts := [];
       shand := «»; stag := (0:int); slbl := 0 |>
End

Definition set_obj_def:
  set_obj (n:num) o img = (img with iobjs := aupd n o img.iobjs)
End

Definition box_add_def:
  box_add img (n:num) b =
    case ALOOKUP img.iobjs n of
      NONE => img
    | SOME o => set_obj n (o with obox := o.obox ++ [b]) img
End

(* a segment ends: its fields become the object's, its sends are released, in order *)
Definition commit_def:
  commit img st =
    let img1 = (case ALOOKUP img.iobjs st.sobj of
                  NONE => img
                | SOME o => set_obj st.sobj (o with <| oflds := st.sflds; obusy := F |>) img) in
      FOLDL send img1 (REVERSE st.souts)
End

(* a segment raised: nothing it did is kept *)
Definition abort_def:
  abort img st =
    case ALOOKUP img.iobjs st.sobj of
      NONE => img
    | SOME o => set_obj st.sobj (o with obusy := F) img
End

Definition launch_def:
  launch img (n:num) o st =
    ((set_obj n (o with obusy := T) img) with irun := img.irun ++ [st])
End

(* at an ask: a fresh request number, a one-shot facet for the reply, the strand stored as data *)
Definition suspend_def:
  suspend img st t m a =
    case t of
      VRef vat f ep ifc =>
        (let q = img.inext in
         let slot = VRef img.ivat q 0 «Resolver» in
         let ty = (case find_sig img.idecls ifc m of SOME (qq, ta1, tr) => tr | NONE => TyC «value» []) in
         let fc = ((facet0 st.sobj (KSlot q) «Resolver») with fonce := T) in
         let kept = (st with <| souts := []; sctl := CVal vunit |>) in
         let img1 = (img with <| inext := q + 1;
                                 ifacets := img.ifacets ++ [(q, fc)];
                                 ipend := img.ipend ++ [(q, Waiting kept ty st.slbl)] |>) in
           commit img1 (st with souts := Msg t m a (SOME slot) :: st.souts))
    | _ => (img with irun := (st with sctl := CRaise (wrong «ask of something that is not a reference»)) :: img.irun)
End

Definition park_def:
  park img st pd =
    let q = img.inext in
      commit (img with <| inext := q + 1; ipend := img.ipend ++ [(q, pd)] |>) st
End

Definition fault_def:
  fault img s = (img with ifaults := TAKE 8 (s :: img.ifaults))
End

(* one transition of the strand at the head, and what follows from how it ended *)
Definition advance_def:
  advance img st =
    case step img st of
      (img1, st1, stt) =>
        (case stt of
           SRun => (img1 with irun := st1 :: img1.irun)
         | SDone v => reply (commit img1 st1) st1.sslot v
         | SFail v =>
             (case st1.sslot of
                NONE => fault (abort img1 st1) (concat [st1.shand; «: »; show_v v])
              | SOME s => refuse (abort img1 st1) (SOME s) (VCon «Raised» [VStr (show_v v)]))
         | SAsk t m a => suspend img1 st1 t m a
         | SHole h => park img1 st1 (AtHole (st1 with souts := []) h)
         | SNoArm v => park img1 st1 (NoArm (st1 with souts := []) v))
End

(* ---- facets ---- *)

Definition kill_facet_def:
  kill_facet img (f:num) =
    case ALOOKUP img.ifacets f of
      NONE => img
    | SOME fc => (img with ifacets := aupd f (fc with flive := F) img.ifacets)
End

(* revoke: the facets in `gone` and every facet descended from one.  A child's
   number is larger than its parent's and the table is in order of number, so
   one pass finds all descendants. *)
Definition revoke_l_def:
  (revoke_l gone [] = []) ∧
  (revoke_l gone ((n, fc)::r) =
     if MEM n gone ∨ (case fc.fparent of SOME p => MEM p gone | NONE => F) then
       (n, (fc with flive := F)) :: revoke_l (n::gone) r
     else (n, fc) :: revoke_l gone r)
End

Definition revoker_def:
  revoker img (tgt:num) sel arg slot =
    if sel = «revoke» then reply (img with ifacets := revoke_l [tgt] img.ifacets) slot vunit
    else if sel = «rebind» then
      (case arg of
         VRef vat g ep ifc =>
           if vat = img.ivat then
             (case (ALOOKUP img.ifacets tgt, ALOOKUP img.ifacets g) of
                (SOME ft, SOME fg) =>
                  (let ft1 = (ft with <| fobj := fg.fobj; fepoch := ft.fepoch + 1 |>) in
                     reply (img with ifacets := aupd tgt ft1 img.ifacets) slot
                           (VRef img.ivat tgt (ft.fepoch + 1) ft.fiface))
              | _ => refuse img slot dead)
           else refuse img slot (VCon «BadArg» [])
       | _ => refuse img slot (VCon «BadArg» []))
    else refuse img slot (VCon «NotUnderstood» [])
End

(* a reply reaches its request: typed, or parked, or dropped with the slot left open *)
Definition resolve_req_def:
  resolve_req img (f:num) (q:num) sel arg =
    case ALOOKUP img.ipend q of
      SOME (Waiting st ty lbl) =>
        if sel = «refuse» then
          box_add (kill_facet img f) st.sobj (BResume q (VCon «Refused» [arg]) T)
        else if vcheck img.idecls ty arg then
          box_add (kill_facet img f) st.sobj (BResume q arg F)
        else if parkable img.idecls ty arg then
          ((kill_facet img f) with ipend := aupd q (Parked st ty lbl arg F) img.ipend)
        else img
    | _ => img
End

(* ---- history, forks and the tables, as values (LANGUAGE.md section 13) ---- *)

(* a frame that is not part of a message: parts = 0.  Only a vat being rebuilt reads them. *)
Definition raw_frames_def:
  (raw_frames img vat (s:num) [] = img) ∧
  (raw_frames img vat s (p::ps) =
     raw_frames (out_frame img vat (implode (enc_num s ++ enc_num 0 ++ enc_num 0 ++ p))) vat (s + 1) ps)
End

(* a fork of this vat as it was after its first n records: a fresh vat id is sent the snapshot the
   history starts from, the first n records, and `go`.  The fork is born a branch (its world-bound
   sends are held).  The reply is the fork's control reference. *)
Definition fork_at_def:
  fork_at img (n:num) =
    let child = img.ivat ++ [img.inext] in
    let base = (if img.ibase = «» then [] else [CHR 5 :: explode img.ibase]) in
    let recs = MAP (λr. CHR 3 :: explode r) (TAKE n (REVERSE img.ihist)) in
    let go = [CHR 4 :: (enc_vid child ++ enc_vid img.ivat)] in
      (raw_frames (img with inext := img.inext + 1) child 0 (base ++ recs ++ go),
       VRef child 0 0 «Ctl»)
End

Definition obj_info_def:
  obj_info img (n, o) =
    VRec [(«class», VStr o.ocls); («id», VInt (n2i n));
          («it», VRef img.ivat o.oface 0
                   (case ALOOKUP img.ifacets o.oface of SOME fc => fc.fiface | NONE => «Any»));
          («live», vbool o.olive); («meta», VRef img.ivat (o.oface + 1) 0 «Meta»)]
End

Definition fk_name_def:
  fk_name k =
    case k of
      KObj => «object»
    | KMeta => «meta»
    | KSlot q => «reply slot»
    | KRev t => strcat «revoker of » (num_to_str t)
    | KCtl => «control»
End

Definition facet_info_def:
  facet_info (n, fc) =
    VRec [(«epoch», VInt (n2i fc.fepoch)); («id», VInt (n2i n)); («iface», VStr fc.fiface);
          («kind», VStr (fk_name fc.fkd)); («live», vbool fc.flive); («obj», VInt (n2i fc.fobj));
          («tag», VInt fc.ftag)]
End

(* ---- the vat's control facet ---- *)

Definition ctl_def:
  ctl img sel arg slot =
    if sel = «install» then
      (if img.iborn then refuse img slot (VCon «NotAllowed» [])
       else
         (case arg of
            VTup [VCode cls ds; VTup args] =>
              (let all = kernel_decls ++ ds in
               let errs = check_prog all in
                 if ¬NULL errs then
                   refuse (fault img (strcat «install: » (str_join «; » errs))) slot
                          (VCon «Raised» [VStr (str_join «; » errs)])
                 else
                   (case find_class cls all of
                      NONE => refuse img slot (VCon «BadArg» [])
                    | SOME (ps, is, ms) =>
                        if ¬vcheck_l all (MAP SND ps) args then refuse img slot (VCon «BadArg» [])
                        else
                          (case new_obj (img with idecls := all) cls args of
                             NONE => refuse img slot (VCon «BadArg» [])
                           | SOME (img1, v) =>
                               reply (img1 with <| iborn := T; ilocal := img1.ilocal ++ img1.ihold;
                                                   ihold := [] |>) slot vunit)))
          | _ => refuse img slot (VCon «BadArg» [])))
    else if sel = «poke» then (img with ipoked := F)
    else if sel = «mark» then img
    else if sel = «speculate» then reply (img with ispec := T) slot vunit
    else if sel = «enact» then
      reply (FOLDL (λi (d, b). if NULL d then out_frame i d b else emit_remote i d (explode b))
                   (img with <| iheld := []; ispec := F |>) img.iheld)
            slot (VInt (n2i (LENGTH img.iheld)))
    else if sel = «drop» then
      reply (img with <| iheld := []; ispec := F |>) slot (VInt (n2i (LENGTH img.iheld)))
    else if sel = «snapshot» then reply img slot (VStr (encode_image img))
    else if sel = «faults» then reply img slot (vlist (MAP VStr img.ifaults))
    else if sel = «history» then reply img slot (VInt (n2i (LENGTH img.ihist)))
    else if sel = «record» then
      (case arg of
         VInt i =>
           (case nth (i2n i) (REVERSE img.ihist) of
              SOME r => reply img slot (VStr r)
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «objects» then reply img slot (vlist (MAP (obj_info img) img.iobjs))
    else if sel = «facets» then reply img slot (vlist (MAP facet_info img.ifacets))
    else if sel = «held» then reply img slot (vlist (MAP (λ(d, b). VStr b) img.iheld))
    else if sel = «fork_at» then
      (case arg of
         VInt i => (let (img1, v) = fork_at img (MIN (i2n i) (LENGTH img.ihist)) in reply img1 slot v)
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «fork» then
      (* as it was before the record that carries this request *)
      (let (img1, v) = fork_at img (nsub (LENGTH img.ihist) 1) in reply img1 slot v)
    else if sel = «same» then
      (case arg of
         VRef v f ep ifc => reply img slot (VRef img.ivat f ep ifc)
       | _ => refuse img slot (VCon «BadArg» []))
    else refuse img slot (VCon «NotUnderstood» [])
End

(* ---- delivery: the one place a message becomes a call ---- *)

Definition arg_ok_def:
  arg_ok img o sel arg ⇔
    case find_class o.ocls img.idecls of
      NONE => T
    | SOME (ps, is, ms) =>
        (case find_sig_any img.idecls is sel of
           SOME (q, a, r) => vcheck img.idecls a arg
         | NONE =>
             (case sig_in sel scriptable of
                SOME (q, a, r) => vcheck img.idecls a arg
              | NONE => T))
End

Definition to_obj_def:
  to_obj img (f:num) fc sel arg slot =
    case ALOOKUP img.iobjs fc.fobj of
      NONE => refuse img slot dead
    | SOME o =>
        if ¬o.olive then refuse img slot dead
        else if fc.fkd = KObj ∧ ¬arg_ok img o sel arg then refuse img slot (VCon «BadArg» [])
        else box_add (if fc.fonce then kill_facet img f else img) fc.fobj (BCall f sel arg slot)
End

Definition accept_def:
  accept img m =
    case m of
      Msg t sel arg slot =>
        (case t of
           VRef vat f ep ifc =>
             if ¬img.iborn ∧ ¬(f = 0 ∧ sel = «install») then (img with ihold := img.ihold ++ [m])
             else
               (case ALOOKUP img.ifacets f of
                  NONE => refuse img slot dead
                | SOME fc =>
                    if ¬fc.flive ∨ fc.fepoch ≠ ep then refuse img slot dead
                    else if ¬(fc.fall ∨ MEM sel fc.fallow) then refuse img slot (VCon «NotAllowed» [])
                    else
                      (case fc.fkd of
                         KSlot q => resolve_req img f q sel arg
                       | KRev tgt => revoker img tgt sel arg slot
                       | KCtl => ctl img sel arg slot
                       | KObj => to_obj img f fc sel arg slot
                       | KMeta => to_obj img f fc sel arg slot))
         | _ => img)
End

(* ---- the meta facet: inspecting and changing an object ---- *)

Definition pend_strand_def:
  pend_strand pd =
    case pd of
      Waiting st ty lbl => st
    | Parked st ty lbl v r => st
    | AtHole st h => st
    | NoArm st v => st
End

Definition pend_wait_def:
  pend_wait pd =
    case pd of
      Waiting st ty lbl => SOME (st, ty, lbl)
    | Parked st ty lbl v r => SOME (st, ty, lbl)
    | _ => NONE
End

Definition pend_info_def:
  pend_info (q, pd) =
    let st = pend_strand pd in
    let (kind, detail) =
      (case pd of
         Waiting s ty lbl => («waiting», pp_ty 0 ty)
       | Parked s ty lbl v r => («parked», show_v v)
       | AtHole s h => («hole», h)
       | NoArm s v => («no arm», show_v v)) in
      VRec [(«detail», VStr detail); («handler», VStr st.shand); («id», VInt (n2i q));
            («kind», VStr kind); («label», VInt (n2i st.slbl))]
End

Definition refs_v_def:
  (refs_v (VInt i) = []) ∧
  (refs_v (VStr s) = []) ∧
  (refs_v (VCon c vs) = refs_vs vs) ∧
  (refs_v (VTup vs) = refs_vs vs) ∧
  (refs_v (VRec fs) = refs_fs fs) ∧
  (refs_v (VClo env p b) = refs_fs env) ∧
  (refs_v (VFn f vs) = refs_vs vs) ∧
  (refs_v (VRef vat f ep ifc) = [VRef vat f ep ifc]) ∧
  (refs_v (VSel i m) = []) ∧
  (refs_v (VAst e) = []) ∧
  (refs_v (VCode cls ds) = []) ∧
  (refs_vs [] = []) ∧
  (refs_vs (v::vs) = refs_v v ++ refs_vs vs) ∧
  (refs_fs [] = []) ∧
  (refs_fs ((n, v)::fs) = refs_v v ++ refs_fs fs)
End

Definition field_tys_def:
  field_tys img o =
    case find_class o.ocls img.idecls of
      SOME (ps, is, ms) => ps ++ state_fields o.omems
    | NONE => []
End

(* a frame as the code that is waiting, with _ where the value will go *)
Definition frame_src_def:
  frame_src f =
    case f of
      FList kd vs env es =>
        (case kd of
           KNode tag => pp 0 (ENode tag (MAP (λv. blank) vs ++ [blank] ++ es))
         | KQuote q => pp 0 (EQuote q))
    | FLet env p b => pp 0 (ELet p blank b)
    | FCase env arms => pp 0 (ECase blank arms)
    | FHandle env arms => pp 0 (EHandle blank arms)
End

Definition frame_env_def:
  frame_env f =
    case f of
      FList kd vs env es => env
    | FLet env p b => env
    | FCase env arms => env
    | FHandle env arms => env
End

(* a suspended strand as data: its continuation, innermost frame first, and its variables *)
Definition strand_info_def:
  strand_info st =
    VRec [(«frames», vlist (MAP (λf. VStr (frame_src f)) st.sstk));
          («handler», VStr st.shand);
          («vars», vlist (MAP (λ(k, v). VTup [VStr k; v]) (FLAT (MAP frame_env st.sstk))))]
End

(* an arm supplied for suspension point l is also written into the handler, for later requests *)
Definition patch_mem_def:
  patch_mem items m =
    case m of
      ENode (NMOn h v p) [b] =>
        ENode (NMOn h v p)
          [FOLDL (λe a. case a of
                          ENode (NArm h1 l p1) [b1] => if h1 = h then patch l [(p1, b1)] e else e
                        | _ => e) b items]
    | _ => m
End

Definition is_decl_def:
  is_decl d ⇔
    case d of
      ENode tag es =>
        (case tag of
           NData n vs cs opn => T
         | NExt n c ts => T
         | NIface n ss => T
         | NObject c ps is => T
         | _ => F)
    | _ => F
End

Definition is_arm_def:
  is_arm d ⇔ case d of ENode (NArm h l p) es => T | _ => F
End

Definition mem_key_def:
  mem_key m =
    case m of
      ENode tag es =>
        (case tag of
           NMState x t => strcat «s:» x
         | NMFun f ps => strcat «f:» f
         | NMOn s v p => strcat «o:» s
         | NMAny p => «any»
         | _ => «?»)
    | _ => «?»
End

Definition put_mem_def:
  (put_mem m [] = [m]) ∧
  (put_mem m (x::r) = if mem_key x = mem_key m then m :: r else x :: put_mem m r)
End

Definition merge_mems_def:
  (merge_mems old [] = old) ∧
  (merge_mems old (m::ms) = merge_mems (put_mem m old) ms)
End

Definition arms_for_def:
  (arms_for h (l:num) [] = []) ∧
  (arms_for h l (a::r) =
     case a of
       ENode (NArm h1 l1 p) [b] =>
         if h1 = h ∧ l1 = l then (p, b) :: arms_for h l r else arms_for h l r
     | _ => arms_for h l r)
End

Definition covers_def:
  (covers c [] ⇔ F) ∧
  (covers c ((p, b)::arms) ⇔
     (case p of
        PCon c1 ps => c1 = c ∨ covers c arms
      | PVar x => T
      | PWild => T
      | _ => covers c arms))
End

(* the constructors an upgrade adds to datatype tn *)
Definition new_ctors_def:
  (new_ctors tn [] = []) ∧
  (new_ctors tn (d::ds) =
     case d of
       ENode (NExt n c ts) es => if n = tn then c :: new_ctors tn ds else new_ctors tn ds
     | _ => new_ctors tn ds)
End

(* LANGUAGE.md 6.5: for a strand of the object waiting at a point where the
   reply is scrutinised, each constructor the upgrade adds to the reply type
   needs an arm, from the frame or from the upgrade *)
Definition owed_one_def:
  owed_one (n:num) items pd =
    case pend_wait pd of
      SOME (st, ty, lbl) =>
        if st.sobj ≠ n then []
        else
          (case (st.sstk, ty) of
             (FCase env fa :: r, TyC tn targs) =>
               MAP (λc. concat [st.shand; «#»; num_to_str lbl; « is waiting and has no case for »; c])
                   (FILTER (λc. ¬covers c (fa ++ arms_for st.shand lbl items)) (new_ctors tn items))
           | _ => [])
    | _ => []
End

Definition owed_def:
  (owed n items [] = []) ∧
  (owed n items ((q, pd)::r) = owed_one n items pd ++ owed n items r)
End

Definition new_states_def:
  (new_states old [] = []) ∧
  (new_states old (m::ms) =
     case m of
       ENode (NMState x t) es =>
         if MEM (mem_key m) (MAP mem_key old) then new_states old ms else m :: new_states old ms
     | _ => new_states old ms)
End

Definition redeclared_def:
  (redeclared old [] = []) ∧
  (redeclared old (m::ms) =
     case m of
       ENode (NMState x t) es =>
         if MEM (mem_key m) (MAP mem_key old) then
           strcat «a state field cannot be declared again: » x :: redeclared old ms
         else redeclared old ms
     | _ => redeclared old ms)
End

(* what installing `items` into object n would be refused for; [] when it would be accepted *)
Definition upgrade_errs_def:
  upgrade_errs img (n:num) o items =
    case find_class o.ocls img.idecls of
      NONE => [«the object has no class»]
    | SOME (ps, is, ms0) =>
        (let ds1 = img.idecls ++ FILTER is_decl items in
         let newm = FILTER (λd. ¬is_decl d ∧ ¬is_arm d) items in
         let ms1 = merge_mems o.omems newm in
         let (funs, st0) = check_items ds1 [] ds1 cst0 in
         let st1 = check_object ds1 funs o.ocls ps is ms1 (st0 with cerrs := []) in
           REVERSE st0.cerrs ++ REVERSE st1.cerrs ++ redeclared o.omems newm ++
           owed n items img.ipend)
End

Definition add_arms_def:
  add_arms st arms =
    case st.sstk of
      (FCase env fa :: r) => (st with sstk := FCase env (fa ++ arms) :: r)
    | _ => st
End

(* the pending table after an upgrade of object n: arms attached; and the entries to wake *)
Definition up_pend_def:
  (up_pend ds (n:num) items [] = ([], [])) ∧
  (up_pend ds n items ((q, pd)::r) =
     let (ps, wake) = up_pend ds n items r in
       (case pd of
          Waiting st ty lbl =>
            ((q, Waiting (if st.sobj = n then add_arms st (arms_for st.shand lbl items) else st) ty lbl)
               :: ps, wake)
        | Parked st ty lbl v rz1 =>
            (let st1 = (if st.sobj = n then add_arms st (arms_for st.shand lbl items) else st) in
               if vcheck ds ty v then ((q, Waiting st1 ty lbl) :: ps, (st.sobj, BResume q v rz1) :: wake)
               else ((q, Parked st1 ty lbl v rz1) :: ps, wake))
        | NoArm st v =>
            if st.sobj = n ∧ ¬NULL (arms_for st.shand st.slbl items) then
              ((q, NoArm (add_arms st (arms_for st.shand st.slbl items)) v) :: ps,
               (n, BResume q v F) :: wake)
            else ((q, pd) :: ps, wake)
        | AtHole st h => ((q, pd) :: ps, wake)))
End

Definition wake_all_def:
  (wake_all img [] = img) ∧
  (wake_all img ((n, b)::r) = wake_all (box_add img n b) r)
End

Definition apply_upgrade_def:
  apply_upgrade img (n:num) o items =
    let ds1 = img.idecls ++ FILTER is_decl items in
    let newm = FILTER (λd. ¬is_decl d ∧ ¬is_arm d) items in
    let fresh_states = new_states o.omems newm in
    let o1 = (o with <| omems := MAP (patch_mem items) (merge_mems o.omems newm);
                        obox := (if NULL fresh_states then o.obox
                                 else BRun (init_seq fresh_states) :: o.obox) |>) in
    let (ps, wake) = up_pend ds1 n items img.ipend in
      wake_all ((set_obj n o1 img) with <| idecls := ds1; ipend := ps |>) wake
End

Definition fill_pend_def:
  (fill_pend (n:num) h x [] = ([], [])) ∧
  (fill_pend n h x ((q, pd)::r) =
     let (ps, wake) = fill_pend n h x r in
       (case pd of
          AtHole st g =>
            if st.sobj = n ∧ g = h then
              (case st.sctl of
                 CExp env e => ((q, AtHole (st with sctl := CExp env x) g) :: ps, (n, BResume q vunit F) :: wake)
               | _ => ((q, pd) :: ps, wake))
            else ((q, pd) :: ps, wake)
        | _ => ((q, pd) :: ps, wake)))
End

Definition sever_slots_def:
  (sever_slots img (n:num) [] = (img, [])) ∧
  (sever_slots img n ((q, pd)::r) =
     if (pend_strand pd).sobj = n then
       sever_slots (refuse img (pend_strand pd).sslot (VCon «Severed» [])) n r
     else (let (img1, ps) = sever_slots img n r in (img1, (q, pd) :: ps)))
End

Definition refuse_box_def:
  (refuse_box img [] = img) ∧
  (refuse_box img (b::r) =
     case b of
       BCall f sel arg slot => refuse_box (refuse img slot dead) r
     | _ => refuse_box img r)
End

Definition kill_facets_def:
  (kill_facets (n:num) [] = []) ∧
  (kill_facets n ((k, fc)::r) =
     (k, (if fc.fobj = n ∧ fc.fkd ≠ KCtl then (fc with flive := F) else fc)) :: kill_facets n r)
End

Definition vres_def:
  vres errs = if NULL errs then VCon «Ok» [vunit] else VCon «Err» [vlist (MAP VStr errs)]
End

Definition meta_call_def:
  meta_call img (n:num) o sel arg slot =
    if sel = «source» then reply img slot (vlist (MAP VAst o.omems))
    else if sel = «state» then
      reply img slot (vlist (MAP (λ(k, v). VTup [VStr k; v]) o.oflds))
    else if sel = «pending» then
      reply img slot (vlist (MAP pend_info (FILTER (λ(q, pd). (pend_strand pd).sobj = n) img.ipend)))
    else if sel = «holds» then reply img slot (vlist (refs_fs o.oflds))
    else if sel = «check» then
      reply img slot (vlist (MAP VStr (upgrade_errs img n o (asts_of (list_of_v arg)))))
    else if sel = «install» then
      (let items = asts_of (list_of_v arg) in
       let errs = upgrade_errs img n o items in
         if NULL errs then reply (apply_upgrade img n o items) slot (vres [])
         else reply img slot (vres errs))
    else if sel = «fill» then
      (case arg of
         VTup [VStr h; VAst x] =>
           (let (ps, wake) = fill_pend n h x img.ipend in
            let o1 = (o with omems := fill_l h x o.omems) in
              reply (wake_all ((set_obj n o1 img) with ipend := ps) wake) slot (vres []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «sever» then
      (case arg of
         VInt i =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME pd =>
                if (pend_strand pd).sobj = n then
                  reply (refuse (img with ipend := adel (i2n i) img.ipend)
                                (pend_strand pd).sslot (VCon «Severed» [])) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | NONE => refuse img slot (VCon «BadArg» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «set_state» then
      (case arg of
         VTup [VStr x; v] =>
           (case ALOOKUP (field_tys img o) x of
              SOME t =>
                if vcheck img.idecls t v then
                  reply (set_obj n (o with oflds := aupd x v o.oflds) img) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «strand» then
      (case arg of
         VInt i =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME pd => reply img slot (strand_info (pend_strand pd))
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «resume» then
      (* answer a waiting request by hand: the value is checked as a reply would be *)
      (case arg of
         VTup [VInt i; v] =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME (Waiting st ty lbl) =>
                if st.sobj = n ∧ vcheck img.idecls ty v then
                  reply (box_add (kill_facet img (i2n i)) n (BResume (i2n i) v F)) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | _ => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «kill» then
      (let (img1, ps) = sever_slots img n img.ipend in
       let img2 = refuse_box img1 o.obox in
       let o1 = (o with <| olive := F; obox := [] |>) in
         reply ((set_obj n o1 img2) with <| ipend := ps; ifacets := kill_facets n img2.ifacets |>)
               slot vunit)
    else refuse img slot (VCon «NotUnderstood» [])
End

(* what an object answers when it has no handler of its own (PROTOCOL.md section 6) *)
Definition describe_def:
  describe img o =
    case find_class o.ocls img.idecls of
      NONE => o.ocls
    | SOME (ps, is, ms) =>
        concat [«object »; o.ocls; « : »; str_join « + » is; implode [CHR 10];
                str_join (implode [CHR 10])
                  (MAP (λi. case find_iface i img.idecls of
                              SOME ss => pp 0 (ENode (NIface i ss) [])
                            | NONE => i) is)]
End

Definition kernel_obj_def:
  kernel_obj img (n:num) o (f:num) sel arg slot =
    let is = (case find_class o.ocls img.idecls of SOME (ps, is1, ms) => is1 | NONE => []) in
      if sel = «describe» then reply img slot (VStr (describe img o))
      else if sel = «exists» then reply img slot (vbool T)
      else if sel = «get» then
        (case arg of
           VStr x =>
             (case (prop_ty img.idecls is x, ALOOKUP o.oflds x) of
                (SOME t, SOME v) => reply img slot v
              | _ => refuse img slot (VCon «NoPart» []))
         | _ => refuse img slot (VCon «BadArg» []))
      else if sel = «set» then
        (case arg of
           VTup [VStr x; v] =>
             (case prop_ty img.idecls is x of
                SOME t =>
                  if vcheck img.idecls t v then
                    reply (set_obj n (o with oflds := aupd x v o.oflds) img) slot vunit
                  else refuse img slot (VCon «BadArg» [])
              | NONE => refuse img slot (VCon «NoPart» []))
         | _ => refuse img slot (VCon «BadArg» []))
      else if sel = «restrict» then
        (case arg of
           VTup [VStr j; names; VInt g] =>
             (case k_restrict img f j (MAP (λv. case v of VStr s => s | _ => «») (list_of_v names)) g of
                (img1, SOME v) => reply img1 slot v
              | (img1, NONE) => refuse img1 slot dead)
         | _ => refuse img slot (VCon «BadArg» []))
      else refuse img slot (VCon «NotUnderstood» [])
End

(* ---- starting the next thing in a mailbox ---- *)

Definition find_on_def:
  (find_on sel [] = NONE) ∧
  (find_on sel (m::ms) =
     case m of
       ENode (NMOn s v p) [b] => if s = sel then SOME (p, v, b) else find_on sel ms
     | _ => find_on sel ms)
End

Definition find_any_def:
  (find_any [] = NONE) ∧
  (find_any (m::ms) =
     case m of
       ENode (NMAny p) [b] => SOME (p, b)
     | _ => find_any ms)
End

Definition next_ready_def:
  (next_ready [] = NONE) ∧
  (next_ready ((n, o)::r) =
     if o.olive ∧ ¬o.obusy ∧ ¬NULL o.obox then SOME (n, o) else next_ready r)
End

Definition start_def:
  start img (n:num) o =
    case o.obox of
      [] => img
    | (b::bs) =>
        (let o1 = (o with obox := bs) in
         let img1 = set_obj n o1 img in
           (case b of
              BRun e =>
                launch img1 n o1 ((strand0 n) with <| sctl := CExp [] e; sflds := o1.oflds;
                                                      shand := «init» |>)
            | BResume q v rz1 =>
                (case ALOOKUP img1.ipend q of
                   NONE => img1
                 | SOME pd =>
                     (let st = pend_strand pd in
                      let ctl1 = (case pd of
                                    AtHole s h => st.sctl
                                  | _ => if rz1 then CRaise v else CVal v) in
                        launch (img1 with ipend := adel q img1.ipend) n o1
                               (st with <| sflds := o1.oflds; sctl := ctl1; souts := [] |>)))
            | BCall f sel arg slot =>
                (case ALOOKUP img1.ifacets f of
                   NONE => refuse img1 slot dead
                 | SOME fc =>
                     if fc.fkd = KMeta then meta_call img1 n o1 sel arg slot
                     else
                       (let st0 = ((strand0 n) with <| sslot := slot; sflds := o1.oflds;
                                                       shand := sel; stag := fc.ftag |>) in
                          (case find_on sel o1.omems of
                             SOME (p, v, body) =>
                               (case pmatch p arg [] of
                                  SOME env =>
                                    launch img1 n o1
                                      (st0 with sctl :=
                                         CExp (if v = «» then env else (v, VInt fc.ftag) :: env) body)
                                | NONE => refuse img1 slot (VCon «BadArg» []))
                           | NONE =>
                               (case find_any o1.omems of
                                  SOME (p, body) =>
                                    (case pmatch p (VTup [VSel fc.fiface sel; arg]) [] of
                                       SOME env => launch img1 n o1 (st0 with sctl := CExp env body)
                                     | NONE => refuse img1 slot (VCon «BadArg» []))
                                | NONE => kernel_obj img1 n o1 f sel arg slot))))))
End

(* ---- a slice of work ---- *)

Definition run_def:
  (run 0 img = img) ∧
  (run (SUC k) img =
     case img.ilocal of
       (m::ms) => run k (accept (img with ilocal := ms) m)
     | [] =>
         (case img.irun of
            (st::sts) => run k (advance (img with irun := sts) st)
          | [] =>
              (case next_ready img.iobjs of
                 NONE => img
               | SOME (n, o) => run k (start img n o))))
End

Definition slice_def:
  slice = (50000:num)
End

Definition busy_def:
  busy img ⇔ ¬NULL img.ilocal ∨ ¬NULL img.irun ∨ IS_SOME (next_ready img.iobjs)
End

(* ---- the link: whole messages, in the order each sender sent them ---- *)

Definition have_all_def:
  (have_all 0 ps ⇔ T) ∧
  (have_all (SUC k) ps ⇔ IS_SOME (ALOOKUP ps k) ∧ have_all k ps)
End

Definition join_parts_def:
  (join_parts 0 ps = []) ∧
  (join_parts (SUC k) ps =
     join_parts k ps ++ [case ALOOKUP ps k of SOME s => s | NONE => «»])
End

Definition release_def:
  (release 0 img sender acc = (img, REVERSE acc)) ∧
  (release (SUC k) img sender acc =
     let s = (case ALOOKUP img.irecv sender of SOME x => x | NONE => 0) in
       (case ALOOKUP img.iwhole (sender, s) of
          NONE => (img, REVERSE acc)
        | SOME w =>
            release k (img with <| iwhole := adel (sender, s) img.iwhole;
                                   irecv := aupd sender (s + 1) img.irecv |>) sender (w :: acc)))
End

Definition link_in_def:
  link_in img sender (stream:num) (part:num) (parts:num) payload =
    let key = (sender, stream) in
    let ps = (part, payload) :: (case ALOOKUP img.iparts key of SOME x => x | NONE => []) in
      if have_all parts ps then
        (let img1 = (img with <| iparts := adel key img.iparts;
                                 iwhole := (key, concat (join_parts parts ps)) :: img.iwhole |>) in
           release (LENGTH img1.iwhole + 1) img1 sender [])
      else ((img with iparts := aupd key ps img.iparts), [])
End

Definition deliver_def:
  deliver dest img w =
    case dec_msg dest (explode w) of
      SOME m => (img with ilocal := img.ilocal ++ [m])
    | NONE => img
End

(* ---- the two rules of the capture and the fork ---- *)

(* every frame carries the image's colour *)
Definition stamp_def:
  stamp (col:num) (dest, body) = concat [implode (enc_vid dest ++ enc_num col); body]
End

(* in a branch, frames for the outside world are kept, in order *)
Definition hold_world_def:
  hold_world img =
    if img.ispec then
      (img with <| iheld := img.iheld ++ REVERSE (FILTER (λ(d, b). NULL d) img.iout);
                   iout := FILTER (λ(d, b). ¬NULL d) img.iout |>)
    else img
End

(* ---- the turn ---- *)

Definition consume_def:
  consume img cs =
    case cs of
      [] => img
    | (c::r1) =>
        if ORD c = 1 then
          (case dec_vid r1 of
             NONE => img
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => img
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => img
                     | SOME (dest, r4) =>
                         (case dec_nums 4 r4 of
                            SOME ([col; stream; part; parts], payload) =>
                              (let img1 = (img with <| icol := MAX img.icol col; ivat := dest |>) in
                               let (img2, ms) = link_in img1 sender stream part parts (implode payload) in
                                 FOLDL (deliver dest) img2 ms)
                          | _ => img))))
        else if ORD c = 2 then
          (case r1 of
             (p::k::bytes) =>
               (img with ilocal := img.ilocal ++
                  [Msg (VRef img.ivat 2 0 «») «device»
                       (VTup [VInt (n2i (ORD p)); VInt (n2i (ORD k)); VStr (implode bytes)]) NONE])
           | _ => img)
        else img
End

(* one record: consume it, do a slice of work, ask for another turn if work remains *)
Definition turn_def:
  turn img r =
    let img1 = consume (img with <| iout := []; iturn := img.iturn + 1 |>) (explode r) in
    let img2 = run slice img1 in
    let img3 = (if busy img2 ∧ ¬img2.ipoked then
                  emit_remote (img2 with ipoked := T) img2.ivat (enc_msg 0 0 «poke» vunit NONE)
                else img2) in
    let img4 = hold_world img3 in
      ((img4 with iout := []), MAP (stamp img4.icol) (REVERSE img4.iout))
End

(* ---- rebuilding a vat from a history ---- *)

(* SOME (number, payload) when the record is a rebuild frame *)
Definition ctl_frame_def:
  ctl_frame cs =
    case cs of
      [] => NONE
    | (c::r1) =>
        if ORD c ≠ 1 then NONE
        else
          (case dec_vid r1 of
             NONE => NONE
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => NONE
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => NONE
                     | SOME (dest, r4) =>
                         (case dec_nums 4 r4 of
                            SOME ([col; stream; part; parts], payload) =>
                              if parts = 0 then SOME (stream, payload) else NONE
                          | _ => NONE))))
End

(* the rebuilt image becomes a live vat under its own id: a branch of `old`, with a fresh link
   and a history that starts here *)
Definition go_live_def:
  go_live img new old =
    let img1 = (img with <| irep := F; ivat := new; ialias := old; ispec := T; isend := [];
                            irecv := []; iparts := []; iwhole := []; iout := []; ipoked := F;
                            ihist := []; ibase := «»; ictl := []; ictln := 0 |>) in
      (img1 with ibase := encode_image img1)
End

Definition apply_ctl_def:
  apply_ctl img p =
    case p of
      [] => img
    | (k::bytes) =>
        if ORD k = 5 then
          (case decode_image (implode bytes) of
             SOME b => (b with <| irep := T; ictl := img.ictl; ictln := img.ictln |>)
           | NONE => img)
        else if ORD k = 3 then
          (* one record of the history: the turn as it was, its output discarded *)
          FST (turn img (implode bytes))
        else if ORD k = 4 then
          (case dec_vid bytes of
             NONE => img
           | SOME (new, r) =>
               (case dec_vid r of
                  NONE => img
                | SOME (old, r2) => go_live img new old))
        else img
End

Definition ctl_drain_def:
  (ctl_drain 0 img = img) ∧
  (ctl_drain (SUC k) img =
     if ¬img.irep then img
     else
       (case ALOOKUP img.ictl img.ictln of
          NONE => img
        | SOME p =>
            ctl_drain k (apply_ctl (img with <| ictl := adel img.ictln img.ictl;
                                                ictln := img.ictln + 1 |>) (explode p))))
End

(* The function host_prog hosts.  A record is kept in the image's history and given to `turn`,
   unless it is a rebuild frame, which only a vat that is not live reads. *)
Definition rturn_def:
  rturn img r =
    case ctl_frame (explode r) of
      NONE => turn (img with ihist := r :: img.ihist) r
    | SOME (s, p) =>
        if img.iborn ∧ ¬img.irep then (img, [])
        else
          (let img1 = ctl_drain (LENGTH img.ictl + 2)
                        (img with <| irep := T; ictl := (s, implode p) :: img.ictl |>) in
             if img1.irep ∨ ¬busy img1 then (img1, [])
             else
               (let img2 = emit_remote (img1 with ipoked := T) img1.ivat
                                       (enc_msg 0 0 «poke» vunit NONE) in
                  ((img2 with iout := []), MAP (stamp img2.icol) (REVERSE img2.iout))))
End

Definition rinit_def:
  rinit =
    <| ivat := []; iborn := F; ihold := []; icol := 0; idecls := kernel_decls;
       iobjs := []; ifacets := [(0, facet0 0 KCtl «Ctl»)]; irun := []; ipend := [];
       inext := 1; isend := []; irecv := []; iparts := []; iwhole := [];
       ispec := F; iheld := []; ipoked := F; ilocal := []; iout := []; iturn := 0;
       ifaults := []; ihist := []; ibase := «»; irep := F; ialias := []; ictl := []; ictln := 0 |>
End

Definition rboot_def:
  rboot = ([] : mlstring list)
End
