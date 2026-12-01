(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the type checker (design/LANGUAGE.md sections 3 and 4).  It runs in
  the vat: on code that arrives (Install, upgrade, eval) and, as vcheck, on
  every value that arrives.  First-order unification; interface width as
  the only subtyping; three effect levels p = 0, q = 1, a = 2 computed with
  the type.

  The checker never fails: an error is recorded in the state and a fresh
  type variable stands for the type, so one pass reports every error.

  What is weaker here than the design, on purpose and listed in the README:
  local `let` is not generalised (functions declared by `fun` at the top of
  a program are); arrows carry no effect annotation (the effect of calling
  a closure taken from a state field is counted as `a`).
*)
Theory resCheck
Ancestors
  mlstring integer resBase resSyntax resText resCodec resExt
Libs
  preamble resTermLib

Datatype:
  cst = <| csub : (num # rty) list;      (* the substitution *)
           cnxt : num;                    (* next variable *)
           cerrs : mlstring list;         (* latest first *)
           ceff : num;                    (* the effect level so far *)
           cdefer : (rty # (mlstring # (rty # rty))) list |>   (* sends whose target type is not yet known:
                                             target, selector, argument, result *)
End

Datatype:
  cx = <| xds : rexp list;                (* declarations in scope *)
          xflds : (mlstring # rty) list;  (* the fields of the enclosing object *)
          xfuns : (mlstring # (rty # num)) list;   (* named functions: type scheme, effect level *)
          xself : mlstring |>             (* the interface `self` is held at *)
End

Definition tint_def:
  tint = TyC «int» []
End

Definition tstr_def:
  tstr = TyC «str» []
End

Definition tbool_def:
  tbool = TyC «bool» []
End

Definition tunit_def:
  tunit = TyTup []
End

Definition tast_def:
  tast = TyC «ast» []
End

Definition tval_def:
  tval = TyC «value» []
End

Definition texn_def:
  texn = TyC «exn» []
End

Definition tlist_def:
  tlist t = TyC «list» [t]
End


Definition cfuel_def:
  cfuel = (2000:num)
End

Definition cerr_def:
  cerr m st = (st with cerrs := m :: st.cerrs)
End

Definition bump_def:
  bump (n:num) st = (st with ceff := MAX n st.ceff)
End

Definition fresh_def:
  fresh st = (TyV st.cnxt, (st with cnxt := st.cnxt + 1))
End

(* ---- declarations ---- *)

Definition find_ctor_in_def:
  (find_ctor_in c [] = NONE) ∧
  (find_ctor_in c ((c1, ts)::r) = if c = c1 then SOME ts else find_ctor_in c r)
End

Definition find_data_def:
  (find_data t [] = NONE) ∧
  (find_data t (d::ds) =
     case d of
       ENode (NData n vs cs opn) es => if n = t then SOME (vs, opn) else find_data t ds
     | _ => find_data t ds)
End

(* the datatype of constructor c: (type name, its type variables, argument types) *)
Definition find_ctor_def:
  (find_ctor all c [] = NONE) ∧
  (find_ctor all c (d::ds) =
     case d of
       ENode (NData n vs cs opn) es =>
         (case find_ctor_in c cs of
            SOME ts => SOME (n, vs, ts)
          | NONE => find_ctor all c ds)
     | ENode (NExt n c1 ts) es =>
         if c = c1 then
           (case find_data n all of
              SOME (vs, opn) => SOME (n, vs, ts)
            | NONE => find_ctor all c ds)
         else find_ctor all c ds
     | _ => find_ctor all c ds)
End

Definition find_iface1_def:
  (find_iface1 i [] = NONE) ∧
  (find_iface1 i (d::ds) =
     case d of
       ENode (NIface n ss) es => if n = i then SOME ss else find_iface1 i ds
     | _ => find_iface1 i ds)
End

(* split a name at each + *)
Definition split_plus_def:
  (split_plus [] cur = [implode (REVERSE cur)]) ∧
  (split_plus (c::r) cur =
     if ORD c = 43 then implode (REVERSE cur) :: split_plus r [] else split_plus r (c::cur))
End

(* an object that speaks several interfaces is held at their sum, written A+B *)
Definition join_ifaces_def:
  join_ifaces is = if NULL is then «Any» else str_join «+» is
End

Definition find_iface_def:
  find_iface i ds =
    case opt_all (MAP (λp. find_iface1 p ds) (split_plus (explode i) [])) of
      NONE => NONE
    | SOME sss => SOME (FLAT sss)
End

Definition find_class_def:
  (find_class k [] = NONE) ∧
  (find_class k (d::ds) =
     case d of
       ENode (NObject c ps is) ms => if c = k then SOME (ps, is, ms) else find_class k ds
     | _ => find_class k ds)
End

Definition sig_in_def:
  (sig_in m [] = NONE) ∧
  (sig_in m (s::ss) =
     case s of
       SSel n q a b => if n = m then SOME (q, a, b) else sig_in m ss
     | SProp n t => sig_in m ss)
End

(* what every object answers without declaring it (PROTOCOL.md section 6) *)
Definition scriptable_def:
  scriptable =
    [SSel «describe» T tunit tstr;
     SSel «get» T tstr tval;
     SSel «set» F (TyTup [tstr; tval]) tunit;
     SSel «exists» T tunit tbool]
End

(* selector m of interface i: is it a query, argument type, reply type *)
Definition find_sig_def:
  find_sig ds i m =
    case (case find_iface i ds of SOME ss => sig_in m ss | NONE => NONE) of
      SOME s => SOME s
    | NONE => sig_in m scriptable
End

Definition find_sig_any_def:
  (find_sig_any ds [] m = NONE) ∧
  (find_sig_any ds (i::is) m =
     case (case find_iface i ds of SOME ss => sig_in m ss | NONE => NONE) of
       SOME s => SOME s
     | NONE => find_sig_any ds is m)
End

Definition sel_names_def:
  (sel_names [] = []) ∧
  (sel_names (s::ss) =
     case s of
       SSel n q a b => n :: sel_names ss
     | SProp n t => sel_names ss)
End

Definition iface_names_def:
  iface_names ds i = case find_iface i ds of SOME ss => sel_names ss | NONE => []
End

(* ref i may be used as ref j: every selector of j is in i at the same type *)
Definition sigs_sub_def:
  (sigs_sub ss [] = T) ∧
  (sigs_sub ss (s::r) =
     case s of
       SSel n q a b => (sig_in n ss = SOME (q, a, b)) ∧ sigs_sub ss r
     | SProp n t => sigs_sub ss r)
End

Definition iface_sub_def:
  iface_sub ds i j ⇔
    i = j ∨ j = «Any» ∨
    (case (find_iface i ds, find_iface j ds) of
       (SOME si, SOME sj) => sigs_sub si sj
     | _ => F)
End

Definition prop_ty_in_def:
  (prop_ty_in x [] = NONE) ∧
  (prop_ty_in x (s::ss) =
     case s of
       SProp n t => if n = x then SOME t else prop_ty_in x ss
     | SSel n q a b => prop_ty_in x ss)
End

Definition prop_ty_def:
  (prop_ty ds [] x = NONE) ∧
  (prop_ty ds (i::is) x =
     case (case find_iface i ds of SOME ss => prop_ty_in x ss | NONE => NONE) of
       SOME t => SOME t
     | NONE => prop_ty ds is x)
End

(* ---- substitution and unification ---- *)

Definition walk_def:
  (walk 0 s t = t) ∧
  (walk (SUC k) s t =
     case t of
       TyV n => (case ALOOKUP s n of SOME u => walk k s u | NONE => t)
     | _ => t)
End

Definition resolve_def:
  (resolve 0 s t = t) ∧
  (resolve (SUC k) s t =
     case walk cfuel s t of
       TyV n => TyV n
     | TyC c ts => TyC c (resolve_l k s ts)
     | TyFun a b => TyFun (resolve k s a) (resolve k s b)
     | TyTup ts => TyTup (resolve_l k s ts)
     | TyRec fs => TyRec (resolve_f k s fs)
     | TyRef i => TyRef i) ∧
  (resolve_l 0 s ts = ts) ∧
  (resolve_l (SUC k) s ts =
     case ts of [] => [] | (t::r) => resolve k s t :: resolve_l k s r) ∧
  (resolve_f 0 s fs = fs) ∧
  (resolve_f (SUC k) s fs =
     case fs of [] => [] | ((n, t)::r) => (n, resolve k s t) :: resolve_f k s r)
Termination
  fuel_tac
End

Definition occurs_def:
  (occurs n (TyV m) ⇔ n = m) ∧
  (occurs n (TyC c ts) ⇔ occurs_l n ts) ∧
  (occurs n (TyFun a b) ⇔ occurs n a ∨ occurs n b) ∧
  (occurs n (TyTup ts) ⇔ occurs_l n ts) ∧
  (occurs n (TyRec fs) ⇔ occurs_f n fs) ∧
  (occurs n (TyRef i) ⇔ F) ∧
  (occurs_l n [] ⇔ F) ∧
  (occurs_l n (t::ts) ⇔ occurs n t ∨ occurs_l n ts) ∧
  (occurs_f n [] ⇔ F) ∧
  (occurs_f n ((l, t)::fs) ⇔ occurs n t ∨ occurs_f n fs)
End

Definition bind_def:
  bind n t st =
    if occurs n (resolve cfuel st.csub t) then cerr «a type that contains itself» st
    else (st with csub := (n, t) :: st.csub)
End

Definition mismatch_def:
  mismatch a b st =
    cerr (concat [«expected »; pp_ty 0 (resolve cfuel st.csub b); « but found »;
                  pp_ty 0 (resolve cfuel st.csub a)]) st
End

(* unify ds st found expected: equal, or found is a reference with at least the selectors expected *)
Definition unify_def:
  (unify 0 ds st a b = cerr «types too deep» st) ∧
  (unify (SUC k) ds st a b =
     case (walk cfuel st.csub a, walk cfuel st.csub b) of
       (TyV n, TyV m) => if n = m then st else bind n (TyV m) st
     | (TyV n, b1) => bind n b1 st
     | (a1, TyV m) => bind m a1 st
     | (TyFun a1 a2, TyFun b1 b2) => unify k ds (unify k ds st b1 a1) a2 b2
     | (TyFun a1 a2, b1) => mismatch (TyFun a1 a2) b1 st
     | (a1, TyC d ys) =>
         (* anything that can be sent may be used where a `value` is expected *)
         if d = «value» then st
         else
           (case a1 of
              TyC c xs =>
                if c = d then unify_l k ds st xs ys (TyC c xs) (TyC d ys)
                else mismatch (TyC c xs) (TyC d ys) st
            | _ => mismatch a1 (TyC d ys) st)
     | (TyTup xs, TyTup ys) => unify_l k ds st xs ys (TyTup xs) (TyTup ys)
     | (TyRec fs, TyRec gs) => unify_f k ds st fs gs (TyRec fs) (TyRec gs)
     | (TyRef i, TyRef j) => if iface_sub ds i j then st else mismatch (TyRef i) (TyRef j) st
     | (a1, b1) => mismatch a1 b1 st) ∧
  (unify_l 0 ds st xs ys wa wb = cerr «types too deep» st) ∧
  (unify_l (SUC k) ds st xs ys wa wb =
     case (xs, ys) of
       ([], []) => st
     | (x::xr, y::yr) => unify_l k ds (unify k ds st x y) xr yr wa wb
     | _ => mismatch wa wb st) ∧
  (unify_f 0 ds st fs gs wa wb = cerr «types too deep» st) ∧
  (unify_f (SUC k) ds st fs gs wa wb =
     case (fs, gs) of
       ([], []) => st
     | ((n, x)::xr, (m, y)::yr) =>
         if n = m then unify_f k ds (unify k ds st x y) xr yr wa wb else mismatch wa wb st
     | _ => mismatch wa wb st)
Termination
  fuel_tac
End

Definition uni_def:
  uni ds st a b = unify cfuel ds st a b
End

(* ---- type schemes: a rigid variable is TyC «'a» [] ---- *)

Definition is_tv_def:
  is_tv n ⇔ 0 < strlen n ∧ ORD (strsub n 0) = 39
End

Definition tvs_of_def:
  (tvs_of (TyV n) acc = acc) ∧
  (tvs_of (TyC c ts) acc =
     if is_tv c then (if MEM c acc then acc else c :: acc) else tvs_of_l ts acc) ∧
  (tvs_of (TyFun a b) acc = tvs_of b (tvs_of a acc)) ∧
  (tvs_of (TyTup ts) acc = tvs_of_l ts acc) ∧
  (tvs_of (TyRec fs) acc = tvs_of_f fs acc) ∧
  (tvs_of (TyRef i) acc = acc) ∧
  (tvs_of_l [] acc = acc) ∧
  (tvs_of_l (t::ts) acc = tvs_of_l ts (tvs_of t acc)) ∧
  (tvs_of_f [] acc = acc) ∧
  (tvs_of_f ((l, t)::fs) acc = tvs_of_f fs (tvs_of t acc))
End

Definition subst_tv_def:
  (subst_tv m (TyV n) = TyV n) ∧
  (subst_tv m (TyC c ts) =
     case ALOOKUP m c of
       SOME t => t
     | NONE => TyC c (subst_tv_l m ts)) ∧
  (subst_tv m (TyFun a b) = TyFun (subst_tv m a) (subst_tv m b)) ∧
  (subst_tv m (TyTup ts) = TyTup (subst_tv_l m ts)) ∧
  (subst_tv m (TyRec fs) = TyRec (subst_tv_f m fs)) ∧
  (subst_tv m (TyRef i) = TyRef i) ∧
  (subst_tv_l m [] = []) ∧
  (subst_tv_l m (t::ts) = subst_tv m t :: subst_tv_l m ts) ∧
  (subst_tv_f m [] = []) ∧
  (subst_tv_f m ((l, t)::fs) = (l, subst_tv m t) :: subst_tv_f m fs)
End

Definition fresh_map_def:
  (fresh_map [] st = ([], st)) ∧
  (fresh_map (v::vs) st =
     let (t, st1) = fresh st in
     let (m, st2) = fresh_map vs st1 in ((v, t)::m, st2))
End

(* instantiate the rigid variables of a list of types together *)
Definition inst_l_def:
  inst_l ts st =
    let (m, st1) = fresh_map (tvs_of_l ts []) st in (subst_tv_l m ts, st1)
End

(* the unresolved variables of a type become rigid: generalisation *)
Definition gen_ty_def:
  (gen_ty (TyV n) = TyC (strcat «'g» (num_to_str n)) []) ∧
  (gen_ty (TyC c ts) = TyC c (gen_ty_l ts)) ∧
  (gen_ty (TyFun a b) = TyFun (gen_ty a) (gen_ty b)) ∧
  (gen_ty (TyTup ts) = TyTup (gen_ty_l ts)) ∧
  (gen_ty (TyRec fs) = TyRec (gen_ty_f fs)) ∧
  (gen_ty (TyRef i) = TyRef i) ∧
  (gen_ty_l [] = []) ∧
  (gen_ty_l (t::ts) = gen_ty t :: gen_ty_l ts) ∧
  (gen_ty_f [] = []) ∧
  (gen_ty_f ((l, t)::fs) = (l, gen_ty t) :: gen_ty_f fs)
End

(* ---- library functions ---- *)

Definition ta_def:
  ta = TyC «'a» []
End


Definition prim_ty_def:
  prim_ty f =
    if f = «add» ∨ f = «sub» ∨ f = «mul» ∨ f = «div» ∨ f = «mod» ∨
       f = «band» ∨ f = «bor» ∨ f = «bxor» ∨ f = «shl» ∨ f = «shr» then SOME ([tint; tint], tint)
    else if f = «lt» ∨ f = «le» ∨ f = «gt» ∨ f = «ge» then SOME ([tint; tint], tbool)
    else if f = «eq» ∨ f = «ne» then SOME ([ta; ta], tbool)
    else if f = «cat» then SOME ([tstr; tstr], tstr)
    else if f = «append» then SOME ([tlist ta; tlist ta], tlist ta)
    else if f = «not» then SOME ([tbool], tbool)
    else if f = «int_to_str» then SOME ([tint], tstr)
    else if f = «str_to_int» then SOME ([tstr], TyC «option» [tint])
    else if f = «str_len» then SOME ([tstr], tint)
    else if f = «str_sub» then SOME ([tstr; tint], tint)
    else if f = «substr» then SOME ([tstr; tint; tint], tstr)
    else if f = «chr» then SOME ([tint], tstr)
    else if f = «str_lt» then SOME ([tstr; tstr], tbool)
    else if f = «show» then SOME ([ta], tstr)
    else if f = «dyn» then SOME ([ta], tval)
    else if f = «parse» then SOME ([tstr], TyC «result» [tlist tast; tstr])
    else if f = «parse_exp» then SOME ([tstr], TyC «result» [tast; tstr])
    else if f = «print_ast» then SOME ([tast], tstr)
    else if f = «definitions» then SOME ([], tlist tstr)
    else if f = «definition» ∨ f = «theorem» then SOME ([tstr], tlist tstr)
    else if f = «theorems» then SOME ([], tlist (TyTup [tstr; tstr]))
    else
      (case ext_prim_ty f of
         NONE => NONE
       | SOME s =>
           (case FST (parse_ty s) of
              TyFun (TyTup ts) r => SOME (ts, r)
            | TyFun a r => SOME ([a], r)
            | _ => NONE))
End

(* ---- patterns ---- *)

Definition infer_pat_def:
  (infer_pat ds g PWild st = (let (t, st1) = fresh st in (t, g, st1))) ∧
  (infer_pat ds g (PVar x) st = (let (t, st1) = fresh st in (t, (x, t)::g, st1))) ∧
  (infer_pat ds g (PLit l) st = ((case l of LInt i => tint | LStr s => tstr), g, st)) ∧
  (infer_pat ds g (PCon c ps) st =
     case find_ctor ds c ds of
       NONE => (let (t, st1) = fresh (cerr (strcat «unknown constructor » c) st) in (t, g, st1))
     | SOME (tn, vs, targs) =>
         (let (m, st1) = fresh_map vs st in
          let (ts, g1, st2) = infer_pats ds g ps st1 in
            (TyC tn (MAP SND m), g1,
             (if LENGTH ts = LENGTH targs then
                unify_l cfuel ds st2 ts (subst_tv_l m targs) (TyTup ts) (TyTup targs)
              else cerr (strcat «wrong number of arguments to » c) st2)))) ∧
  (infer_pat ds g (PTup ps) st =
     (let (ts, g1, st1) = infer_pats ds g ps st in (TyTup ts, g1, st1))) ∧
  (infer_pats ds g [] st = ([], g, st)) ∧
  (infer_pats ds g (p::ps) st =
     let (t, g1, st1) = infer_pat ds g p st in
     let (ts, g2, st2) = infer_pats ds g1 ps st1 in (t::ts, g2, st2))
End

(* ---- expressions ---- *)

Definition antis_def:
  (antis (ELit l) = []) ∧
  (antis (EVar x) = []) ∧
  (antis (ENode tag es) = antis_l es) ∧
  (antis (EFn p b) = antis b) ∧
  (antis (ELet p a b) = antis a ++ antis b) ∧
  (antis (ECase s arms) = antis s ++ antis_a arms) ∧
  (antis (EHandle a arms) = antis a ++ antis_a arms) ∧
  (antis (EHole h t) = []) ∧
  (antis (EQuote q) = []) ∧
  (antis (EAnti a) = [a]) ∧
  (antis_l [] = []) ∧
  (antis_l (e::es) = antis e ++ antis_l es) ∧
  (antis_a [] = []) ∧
  (antis_a ((p, e)::arms) = antis e ++ antis_a arms)
End

Definition rec2_def:
  rec2 a ta b tb = TyRec [(a, ta); (b, tb)]
End

(* the type of a node from the types of its children *)
Definition node_ty_def:
  node_ty cx tag ts st =
    case tag of
      NCon c =>
        (case find_ctor cx.xds c cx.xds of
           NONE => fresh (cerr (strcat «unknown constructor » c) st)
         | SOME (tn, vs, targs) =>
             (let (m, st1) = fresh_map vs st in
                (TyC tn (MAP SND m),
                 (if LENGTH ts = LENGTH targs then
                    unify_l cfuel cx.xds st1 ts (subst_tv_l m targs) (TyTup ts) (TyTup targs)
                  else cerr (strcat «wrong number of arguments to » c) st1))))
    | NTup => (TyTup ts, st)
    | NRec ls => (TyRec (zip ls ts), st)
    | NProj l =>
        (case ts of
           [t] =>
             (case walk cfuel st.csub t of
                TyRec fs =>
                  (case ALOOKUP fs l of
                     SOME u => (u, st)
                   | NONE => fresh (cerr (strcat «no field » l) st))
              | _ =>
                  (* not known yet: settled with the sends, under the name .l *)
                  (let (r, st1) = fresh st in
                     (r, (st1 with cdefer := (t, (strcat «.» l, (tunit, r))) :: st1.cdefer))))
         | _ => fresh (cerr «bad projection» st))
    | NApp =>
        (case ts of
           [tf; tx] => (let (r, st1) = fresh st in (r, uni cx.xds st1 tf (TyFun tx r)))
         | _ => fresh (cerr «bad application» st))
    | NSeq => (case ts of [a; b] => (b, st) | _ => fresh (cerr «bad sequence» st))
    | NRaise =>
        (case ts of
           [t] => fresh (uni cx.xds st t texn)
         | _ => fresh (cerr «bad raise» st))
    | NAssign x =>
        (case (ALOOKUP cx.xflds x, ts) of
           (SOME tf, [t]) => (tunit, bump 2 (uni cx.xds st t tf))
         | _ => (tunit, cerr (strcat «not a state field: » x) st))
    | NPrim f =>
        (case prim_ty f of
           NONE => fresh (cerr (strcat «unknown prim » f) st)
         | SOME (targs, tres) =>
             (case inst_l (tres :: targs) st of
                (tr::tas, st1) =>
                  (tr, (if LENGTH ts = LENGTH tas then
                          unify_l cfuel cx.xds st1 ts tas (TyTup ts) (TyTup tas)
                        else cerr (strcat «wrong number of arguments to prim » f) st1))
              | (_, st1) => fresh st1))
    | NAsk lbl m =>
        (case ts of
           [tt; tx] =>
             (case walk cfuel st.csub tt of
                TyRef i =>
                  (case find_sig cx.xds i m of
                     SOME (q, a, r) => (r, bump (if q then 1 else 2) (uni cx.xds st tx a))
                   | NONE => fresh (cerr (concat [«interface »; i; « has no selector »; m]) st))
              | _ =>
                  (let (r, st1) = fresh st in
                     (r, bump 2 (st1 with cdefer := (tt, (m, (tx, r))) :: st1.cdefer))))
         | _ => fresh (cerr «bad ask» st))
    | NAskV lbl => (tval, bump 2 st)
    | NTell m =>
        (case ts of
           [tt; tx] =>
             (case walk cfuel st.csub tt of
                TyRef i =>
                  (case find_sig cx.xds i m of
                     SOME (q, a, r) => (tunit, bump 2 (uni cx.xds st tx a))
                   | NONE => (tunit, cerr (concat [«interface »; i; « has no selector »; m]) st))
              | _ => (tunit, bump 2 (st with cdefer := (tt, (m, (tx, tunit))) :: st.cdefer)))
         | _ => (tunit, cerr «bad tell» st))
    | NTellV => (tunit, bump 2 st)
    | NNew c =>
        (case find_class c cx.xds of
           NONE => fresh (cerr (strcat «unknown class » c) st)
         | SOME (ps, is, ms) =>
             (rec2 «it» (TyRef (join_ifaces is)) «meta» (TyRef «Meta»),
              bump 2 (if LENGTH ts = LENGTH ps then
                        unify_l cfuel cx.xds st ts (MAP SND ps) (TyTup ts) (TyTup (MAP SND ps))
                      else cerr (strcat «wrong number of arguments to new » c) st)))
    | NSpawn =>
        (case ts of
           (tc::targs) =>
             (case walk cfuel st.csub tc of
                TyC cd [TyC k []] =>
                  (case find_class k cx.xds of
                     SOME (ps, is, ms) =>
                       (TyRec [(«ctl», TyRef «Ctl»);
                               («it», TyRef (join_ifaces is));
                               («meta», TyRef «Meta»)],
                        bump 2 (if LENGTH targs = LENGTH ps then
                                  unify_l cfuel cx.xds st targs (MAP SND ps) (TyTup targs)
                                          (TyTup (MAP SND ps))
                                else cerr (strcat «wrong number of arguments to spawn » k) st))
                   | NONE =>
                       (TyRec [(«ctl», TyRef «Ctl»); («it», TyRef «Any»); («meta», TyRef «Meta»)],
                        bump 2 st))
              | _ => fresh (cerr «spawn of something not known to be code» st))
         | _ => fresh (cerr «bad spawn» st))
    | NRestrict j =>
        (case ts of
           [tr; tg] =>
             (rec2 «it» (TyRef j) «revoke» (TyRef «Revoker»),
              bump 2 (uni cx.xds (uni cx.xds st tr (TyRef j)) tg tint))
         | _ => fresh (cerr «bad restrict» st))
    | NCheck c =>
        (case ts of
           [t] => (TyC «result» [TyC «code» [TyC c []]; tlist tstr], uni cx.xds st t (tlist tast))
         | _ => fresh (cerr «bad check» st))
    | NEval =>
        (case ts of
           [t; te; th] =>
             (TyTup [tval; tstr],
              bump 2 (uni cx.xds (uni cx.xds (uni cx.xds st t tast) te (tlist (TyTup [tstr; tval])))
                         th (tlist (TyTup [tstr; tstr]))))
         | _ => fresh (cerr «bad eval» st))
    | NCast t => (t, st)
    | NSelf => (TyRef cx.xself, st)
    | NDefer => (TyRef «Resolver», bump 2 st)
    | NSel i m => (TyC «sel» [], st)
    | _ => fresh (cerr «a declaration where an expression is expected» st)
End

Definition infer_def:
  (infer cx g (ELit l) st = ((case l of LInt i => tint | LStr s => tstr), st)) ∧
  (infer cx g (EVar x) st =
     case ALOOKUP g x of
       SOME t => (t, st)
     | NONE =>
         (case ALOOKUP cx.xflds x of
            SOME t => (t, bump 1 st)
          | NONE =>
              (case ALOOKUP cx.xfuns x of
                 SOME (t, lv) =>
                   (case inst_l [t] st of
                      ([t1], st1) => (t1, bump lv st1)
                    | (_, st1) => fresh st1)
               | NONE => fresh (cerr (strcat «unbound » x) st)))) ∧
  (infer cx g (ENode tag es) st =
     let (ts, st1) = infer_l cx g es st in
       (case (tag, es) of
          (NApp, [EVar f; a]) =>
            (* calling a closure kept in a state field may do anything *)
            node_ty cx tag ts (if IS_SOME (ALOOKUP g f) then st1
                               else if IS_SOME (ALOOKUP cx.xflds f) then bump 2 st1 else st1)
        | _ => node_ty cx tag ts st1)) ∧
  (infer cx g (EFn p b) st =
     let (tp, g1, st1) = infer_pat cx.xds g p st in
     let (tb, st2) = infer cx g1 b st1 in (TyFun tp tb, st2)) ∧
  (infer cx g (ELet p a b) st =
     let (t1, st1) = infer cx g a st in
     let (tp, g1, st2) = infer_pat cx.xds g p st1 in
       infer cx g1 b (uni cx.xds st2 t1 tp)) ∧
  (infer cx g (ECase s arms) st =
     let (t1, st1) = infer cx g s st in
     let (r, st2) = fresh st1 in (r, infer_a cx g arms t1 r st2)) ∧
  (infer cx g (EHandle a arms) st =
     let (t1, st1) = infer cx g a st in (t1, infer_a cx g arms texn t1 st1)) ∧
  (infer cx g (EHole h t) st = (t, bump 2 st)) ∧
  (infer cx g (EQuote q) st = (tast, infer_q cx g (antis q) st)) ∧
  (infer cx g (EAnti a) st = fresh (cerr «~ outside a quotation» st)) ∧
  (infer_l cx g [] st = ([], st)) ∧
  (infer_l cx g (e::es) st =
     let (t, st1) = infer cx g e st in
     let (ts, st2) = infer_l cx g es st1 in (t::ts, st2)) ∧
  (infer_a cx g [] ts r st = st) ∧
  (infer_a cx g ((p, e)::arms) ts r st =
     let (tp, g1, st1) = infer_pat cx.xds g p st in
     let (te, st2) = infer cx g1 e (uni cx.xds st1 ts tp) in
       infer_a cx g arms ts r (uni cx.xds st2 te r)) ∧
  (infer_q cx g [] st = st) ∧
  (infer_q cx g (a::r) st =
     let (t, st1) = infer cx g a st in infer_q cx g r (uni cx.xds st1 t tast))
Termination
  (* UNBUILT.  infer_q is called on `antis q`, which are subterms of q but
     not syntactically: the measure is the size of the term, with
     rexp_size a < rexp_size q for MEM a (antis q) as the lemma. *)
  cheat
End

(* ---- members and programs ---- *)

(* the sends put off because the type of their target was not known when they were met *)
Definition solve_defer_def:
  (solve_defer ds [] st = st) ∧
  (solve_defer ds ((tt, (m, (tx, r)))::rest) st =
     solve_defer ds rest
       (case walk cfuel st.csub tt of
          TyRec fs =>
            (case ALOOKUP fs (implode (DROP 1 (explode m))) of
               SOME u => uni ds st u r
             | NONE => cerr (strcat «no field » m) st)
        | TyRef i =>
            (case find_sig ds i m of
               SOME (q, a, rr) => uni ds (uni ds st tx a) rr r
             | NONE => cerr (concat [«interface »; i; « has no selector »; m]) st)
        | TyV n => (st with cdefer := (tt, (m, (tx, r))) :: st.cdefer)   (* not known yet: again *)
        | _ => cerr (strcat «send to something not known to be a reference: » m) st))
End

Definition defer_errs_def:
  (defer_errs [] st = st) ∧
  (defer_errs ((tt, (m, (tx, r)))::rest) st =
     defer_errs rest (cerr (strcat «send to something not known to be a reference: » m) st))
End

(* The sends put off are settled in the order they were met, and again while that settles
   any: settling one can give the type another was waiting for. *)
Definition settle_k_def:
  (settle_k 0 ds st = defer_errs (REVERSE st.cdefer) (st with cdefer := [])) ∧
  (settle_k (SUC k) ds st =
     let todo = REVERSE st.cdefer in
     let st1 = solve_defer ds todo (st with cdefer := []) in
       if NULL st1.cdefer then st1
       else if LENGTH st1.cdefer < LENGTH todo then settle_k k ds st1
       else defer_errs (REVERSE st1.cdefer) (st1 with cdefer := []))
End

Definition settle_def:
  settle ds st = settle_k (LENGTH st.cdefer) ds st
End

Definition cst0_def:
  cst0 = <| csub := []; cnxt := 0; cerrs := []; ceff := 0; cdefer := [] |>
End

Definition state_fields_def:
  (state_fields [] = []) ∧
  (state_fields (m::ms) =
     case m of
       ENode (NMState x t) es => (x, t) :: state_fields ms
     | _ => state_fields ms)
End

(* member functions get a type variable each before any body is checked *)
Definition pre_funs_def:
  (pre_funs [] st = ([], st)) ∧
  (pre_funs (m::ms) st =
     case m of
       ENode (NMFun f ps) es =>
         (let (t, st1) = fresh st in
          let (r, st2) = pre_funs ms st1 in ((f, (t, 2:num))::r, st2))
     | _ => pre_funs ms st)
End

Definition fun_ty_def:
  (fun_ty [] tb = tb) ∧
  (fun_ty (t::ts) tb = TyFun t (fun_ty ts tb))
End

Definition has_any_def:
  (has_any [] ⇔ F) ∧
  (has_any (m::ms) ⇔ (case m of ENode (NMAny p) es => T | _ => has_any ms))
End

Definition has_on_def:
  (has_on m [] ⇔ F) ∧
  (has_on m (x::ms) ⇔ (case x of ENode (NMOn n v p) es => n = m ∨ has_on m ms | _ => has_on m ms))
End

Definition missing_def:
  (missing ds ms [] = []) ∧
  (missing ds ms (i::is) =
     FILTER (λn. ¬has_on n ms) (iface_names ds i) ++ missing ds ms is)
End

Definition check_member_def:
  check_member cx is m st =
    case m of
      ENode (NMState x t) [e] =>
        (let (te, st1) = infer cx [] e st in uni cx.xds st1 te t)
    | ENode (NMFun f ps) [b] =>
        (let (tps, g1, st1) = infer_pats cx.xds [] ps st in
         let (tb, st2) = infer cx g1 b st1 in
           (case ALOOKUP cx.xfuns f of
              SOME (tf, lv) => uni cx.xds st2 (fun_ty tps tb) tf
            | NONE => st2))
    | ENode (NMOn sel v p) [b] =>
        (case (case find_sig_any cx.xds is sel of
                 SOME s => SOME s
               | NONE => sig_in sel scriptable) of
           NONE => cerr (strcat «no interface of this object has selector » sel) st
         | SOME (q, a, r) =>
             (let (tp, g1, st1) = infer_pat cx.xds [] p (st with ceff := 0) in
              let g2 = (if v = «» then g1 else (v, tint)::g1) in
              let (tb, st2) = infer cx g2 b (uni cx.xds st1 a tp) in
              let st3 = uni cx.xds st2 tb r in
                if q ∧ 1 < st3.ceff then
                  cerr (concat [«query »; sel; « acts: it assigns, tells, creates or asks a non-query»]) st3
                else st3))
    | ENode (NMAny p) [b] =>
        (let (tp, g1, st1) = infer_pat cx.xds [] p st in
         let (tb, st3) = infer cx g1 b (uni cx.xds st1 tp (TyTup [TyC «sel» []; tval])) in st3)
    | ENode (NArm h l p) [b] => st
    | _ => cerr «not a member» st
End

Definition check_members_def:
  (check_members cx is [] st = st) ∧
  (check_members cx is (m::ms) st = check_members cx is ms (check_member cx is m st))
End

(* a type with an arrow in it: its values do not cross between objects *)
Definition has_fun_def:
  (has_fun (TyV n) ⇔ F) ∧
  (has_fun (TyC c ts) ⇔ has_fun_l ts) ∧
  (has_fun (TyFun a b) ⇔ T) ∧
  (has_fun (TyTup ts) ⇔ has_fun_l ts) ∧
  (has_fun (TyRec fs) ⇔ has_fun_f fs) ∧
  (has_fun (TyRef i) ⇔ F) ∧
  (has_fun_l [] ⇔ F) ∧
  (has_fun_l (t::ts) ⇔ has_fun t ∨ has_fun_l ts) ∧
  (has_fun_f [] ⇔ F) ∧
  (has_fun_f ((l, t)::fs) ⇔ has_fun t ∨ has_fun_f fs)
End

(* the context an object's code is typed in, and the state after its members are checked: its
   fields are its parameters and its state; `self` is the sum of its interfaces *)
Definition obj_cx_def:
  obj_cx ds funs ps is ms st =
    let (mf, st1) = pre_funs ms st in
    let cx = <| xds := ds; xflds := ps ++ state_fields ms; xfuns := mf ++ funs;
                xself := join_ifaces is |> in
      (cx, settle ds (check_members cx is ms st1))
End

(* A closure names the fields of the object that made it, so no parameter of a class has a
   function in its type: a closure never reaches another object. *)
Definition check_object_def:
  check_object ds funs c ps is ms st =
    let (cx, st2) = obj_cx ds funs ps is ms st in
    let miss = (if has_any ms then [] else missing ds ms is) in
    let st3 = (if has_fun_l (MAP SND ps) then
                 cerr (concat [«object »; c; « has a parameter of function type»]) st2
               else st2) in
      if NULL miss then st3
      else cerr (concat [«object »; c; « has no handler for »; str_join «, » miss]) st3
End

(* declarations in order; a top-level function is generalised once checked *)
Definition check_items_def:
  (check_items ds funs [] st = (funs, st)) ∧
  (check_items ds funs (d::r) st =
     case d of
       ENode (NMFun f ps) [b] =>
         (let (tf, st1) = fresh st in
          let cx = <| xds := ds; xflds := []; xfuns := (f, (tf, 0:num)) :: funs; xself := «Any» |> in
          let (tps, g1, st2) = infer_pats ds [] ps (st1 with ceff := 0) in
          let (tb, st3) = infer cx g1 b st2 in
          let st4 = settle ds (uni ds st3 (fun_ty tps tb) tf) in
            check_items ds ((f, (gen_ty (resolve cfuel st4.csub tf), st4.ceff)) :: funs) r st4)
     | ENode (NObject c ps is) ms => check_items ds funs r (check_object ds funs c ps is ms st)
     | ENode (NData n vs cs opn) es => check_items ds funs r st
     | ENode (NExt n c ts) es =>
         (case find_data n ds of
            SOME (vs, T) => check_items ds funs r st
          | SOME (vs, F) => check_items ds funs r (cerr (strcat «not an open datatype: » n) st)
          | NONE => check_items ds funs r (cerr (strcat «unknown datatype » n) st))
     | ENode (NIface n ss) es => check_items ds funs r st
     | _ => check_items ds funs r (cerr «not a declaration» st))
End

(* a whole program: the messages, earliest first; [] when it checks *)
Definition check_prog_def:
  check_prog ds =
    let (funs, st) = check_items ds [] ds cst0 in REVERSE st.cerrs
End

Definition prog_funs_def:
  prog_funs ds = FST (check_items ds [] ds cst0)
End

(* ---- values ---- *)

(* v is a value of sendable type t under declarations ds *)
Definition vcheck_def:
  (vcheck ds t (VInt i) ⇔ t = tint ∨ t = tval ∨ (case t of TyV n => T | TyC c ts => is_tv c | _ => F)) ∧
  (vcheck ds t (VStr s) ⇔ t = tstr ∨ t = tval ∨ (case t of TyV n => T | TyC c ts => is_tv c | _ => F)) ∧
  (vcheck ds t (VCon c vs) ⇔
     case t of
       TyV n => T
     | TyC tn targs =>
         if tn = «value» ∨ is_tv tn then T
         else
           (case find_ctor ds c ds of
              NONE => F
            | SOME (dn, tvs, cargs) =>
                dn = tn ∧ LENGTH tvs = LENGTH targs ∧
                vcheck_l ds (subst_tv_l (zip tvs targs) cargs) vs)
     | _ => F) ∧
  (vcheck ds t (VTup vs) ⇔
     case t of
       TyV n => T
     | TyTup ts => vcheck_l ds ts vs
     | TyC c ts => c = «value» ∨ is_tv c
     | _ => F) ∧
  (vcheck ds t (VRec fs) ⇔
     case t of
       TyV n => T
     | TyRec tfs => vcheck_f ds tfs fs
     | TyC c ts => c = «value» ∨ is_tv c
     | _ => F) ∧
  (vcheck ds t (VClo env p b) ⇔ F) ∧
  (vcheck ds t (VFn f vs) ⇔ F) ∧
  (vcheck ds t (VRef vat f ep ifc) ⇔
     case t of
       TyV n => T
     | TyRef j => iface_sub ds ifc j
     | TyC c ts => c = «value» ∨ is_tv c
     | _ => F) ∧
  (vcheck ds t (VSel i m) ⇔ t = TyC «sel» [] ∨ t = tval ∨ (case t of TyV n => T | _ => F)) ∧
  (vcheck ds t (VAst e) ⇔ t = tast ∨ t = tval ∨ (case t of TyV n => T | TyC c ts => is_tv c | _ => F)) ∧
  (vcheck ds t (VCode cls cds) ⇔
     case t of
       TyV n => T
     | TyC c ts => c = «value» ∨ (c = «code» ∧ ts = [TyC cls []])
     | _ => F) ∧
  (vcheck_l ds ts [] ⇔ NULL ts) ∧
  (vcheck_l ds ts (v::vs) ⇔
     case ts of
       [] => F
     | (t::tr) => vcheck ds t v ∧ vcheck_l ds tr vs) ∧
  (vcheck_f ds ts [] ⇔ NULL ts) ∧
  (vcheck_f ds ts ((n, v)::fs) ⇔
     case ts of
       [] => F
     | ((m, t)::tr) => n = m ∧ vcheck ds t v ∧ vcheck_f ds tr fs)
End

(* a reply that does not type because its constructor is newer than the type known here *)
Definition parkable_def:
  parkable ds t v ⇔
    case (t, v) of
      (TyC tn targs, VCon c vs) =>
        (case find_data tn ds of
           SOME (tvs, T) => (case find_ctor ds c ds of NONE => T | SOME x => F)
         | _ => F)
    | _ => F
End

(* a constructor of an open datatype: a case with no arm for it parks *)
Definition open_con_def:
  open_con ds v ⇔
    case v of
      VCon c vs =>
        (case find_ctor ds c ds of
           SOME (tn, tvs, targs) => (case find_data tn ds of SOME (x, T) => T | _ => F)
         | NONE => F)
    | _ => F
End

(* ---- the type of a value ---- *)

(* The principal type of a value in context cx.  A closure is typed by typing its code in the
   types of the values it captured; a named function by its declaration.  So a value that holds
   code is typed like any other, and a configuration of the machine (a frame, a strand) can be
   typed from what it contains (below). *)
Definition ty_of_v_def:
  (ty_of_v cx (VInt i) st = (tint, st)) ∧
  (ty_of_v cx (VStr s) st = (tstr, st)) ∧
  (ty_of_v cx (VCon c vs) st =
     case find_ctor cx.xds c cx.xds of
       NONE => (tval, st)
     | SOME (tn, tvs, targs) =>
         (let (m, st1) = fresh_map tvs st in
          let (ts, st2) = ty_of_vs cx vs st1 in
          let st3 = (if LENGTH ts = LENGTH targs then
                       unify_l cfuel cx.xds st2 ts (subst_tv_l m targs) (TyTup ts) (TyTup targs)
                     else cerr «ill-formed value» st2) in
            (* a value whose parts have no one type (a list of different things) is a list of
               `value`, if it is that, and otherwise a `value` *)
            if LENGTH st.cerrs < LENGTH st3.cerrs then
              (let t = TyC tn (MAP (λx. tval) tvs) in
                 if vcheck cx.xds t (VCon c vs) then (t, st) else (tval, st))
            else (TyC tn (MAP SND m), st3))) ∧
  (ty_of_v cx (VTup vs) st = (let (ts, st1) = ty_of_vs cx vs st in (TyTup ts, st1))) ∧
  (ty_of_v cx (VRec fs) st = (let (ts, st1) = ty_of_fs cx fs st in (TyRec ts, st1))) ∧
  (ty_of_v cx (VClo env p b) st =
     let (g, st1) = ty_of_fs cx env st in infer cx g (EFn p b) st1) ∧
  (ty_of_v cx (VFn f vs) st =
     case ALOOKUP cx.xfuns f of
       NONE => fresh (cerr (strcat «a function that is not declared: » f) st)
     | SOME (t, lv) =>
         (case inst_l [t] st of
            ([t1], st1) =>
              (let (ts, st2) = ty_of_vs cx vs st1 in
               let (r, st3) = fresh st2 in (r, uni cx.xds st3 t1 (fun_ty ts r)))
          | (_, st1) => fresh st1)) ∧
  (ty_of_v cx (VRef vat f ep ifc) st = (TyRef ifc, st)) ∧
  (ty_of_v cx (VSel i m) st = (TyC «sel» [], st)) ∧
  (ty_of_v cx (VAst e) st = (tast, st)) ∧
  (ty_of_v cx (VCode cls cds) st = (TyC «code» [TyC cls []], st)) ∧
  (ty_of_vs cx [] st = ([], st)) ∧
  (ty_of_vs cx (v::vs) st =
     let (t, st1) = ty_of_v cx v st in
     let (ts, st2) = ty_of_vs cx vs st1 in (t::ts, st2)) ∧
  (ty_of_fs cx [] st = ([], st)) ∧
  (ty_of_fs cx ((n, v)::fs) st =
     let (t, st1) = ty_of_v cx v st in
     let (ts, st2) = ty_of_fs cx fs st1 in ((n, t)::ts, st2))
End

(* the type a value was given when it was made, if it is written down and the value has it *)
Definition hint_ty_def:
  hint_ty ds hints n v =
    case ALOOKUP hints n of
      NONE => NONE
    | SOME s =>
        if s = «» then NONE
        else
          (let (t, err) = parse_ty s in
             if err = «» ∧ NULL (tvs_of t []) ∧ vcheck ds t v then SOME t else NONE)
End

Definition env_tys_def:
  (env_tys cx hints [] st = ([], st)) ∧
  (env_tys cx hints ((n, v)::r) st =
     let (t, st1) = (case hint_ty cx.xds hints n v of SOME t0 => (t0, st) | NONE => ty_of_v cx v st) in
     let (g, st2) = env_tys cx hints r st1 in ((n, t)::g, st2))
End

(* ---- eval: an expression against the types of the values it is given ---- *)

(* an expression typed at a listener: its free names are the given values; errors, and its type *)
Definition check_eval_def:
  check_eval ds funs env hints e =
    let cx = <| xds := ds; xflds := []; xfuns := funs; xself := «Any» |> in
    let (g, st1) = env_tys cx hints env cst0 in
    let (t, st3) = infer cx g e st1 in
    let st2 = settle ds st3 in
      (REVERSE st2.cerrs, resolve cfuel st2.csub t)
End

(* ---- the type of a configuration: frames, strands, fields (LANGUAGE.md section 4) ---- *)

Definition unis_ast_def:
  (unis_ast ds [] st = st) ∧
  (unis_ast ds (t::ts) st = unis_ast ds ts (uni ds st t tast))
End

(* a frame that is given a value of type tin: the type of what it passes on *)
Definition frame_ty_def:
  frame_ty cx f tin st =
    case f of
      FList kd vs env es =>
        (let (tvs, st1) = ty_of_vs cx (REVERSE vs) st in
         let (g, st2) = ty_of_fs cx env st1 in
         let (tes, st3) = infer_l cx g es st2 in
           (case kd of
              KNode tag => node_ty cx tag (tvs ++ [tin] ++ tes) st3
            | KQuote q => (tast, unis_ast cx.xds (tvs ++ [tin] ++ tes) st3)))
    | FLet env p b =>
        (let (g, st1) = ty_of_fs cx env st in
         let (tp, g1, st2) = infer_pat cx.xds g p st1 in
           infer cx g1 b (uni cx.xds st2 tin tp))
    | FCase env arms =>
        (let (g, st1) = ty_of_fs cx env st in
         let (r, st2) = fresh st1 in (r, infer_a cx g arms tin r st2))
    | FHandle env arms =>
        (let (g, st1) = ty_of_fs cx env st in (tin, infer_a cx g arms texn tin st1))
End

Definition stack_ty_def:
  (stack_ty cx [] tin st = (tin, st)) ∧
  (stack_ty cx (f::fs) tin st =
     let (t, st1) = frame_ty cx f tin st in stack_ty cx fs t st1)
End

(* a raise has every type: the frames it will skip are typed with a variable *)
Definition ctl_ty_def:
  ctl_ty cx c st =
    case c of
      CExp env e => (let (g, st1) = ty_of_fs cx env st in infer cx g e st1)
    | CVal v => ty_of_v cx v st
    | CRaise v => (let (t, st1) = ty_of_v cx v st in fresh (uni cx.xds st1 t texn))
End

(* a strand: what its control gives (or, for one that waits, a reply of type tin) goes down
   its stack *)
Definition strand_ty_def:
  strand_ty cx sd tin st =
    let (t, st1) = (case tin of SOME ty => (ty, st) | NONE => ctl_ty cx sd.sctl st) in
    let (r, st2) = stack_ty cx sd.sstk t st1 in settle cx.xds st2
End

Definition pend_strand_def:
  pend_strand pd =
    case pd of
      Waiting sd ty lbl => sd
    | Parked sd ty lbl v r => sd
    | AtHole sd h => sd
    | NoArm sd v => sd
End

Definition pend_tin_def:
  pend_tin pd =
    case pd of
      Waiting sd ty lbl => SOME ty
    | Parked sd ty lbl v r => SOME ty
    | AtHole sd h => NONE
    | NoArm sd v => NONE
End

(* the suspended strands of object n; one that does not type is named *)
Definition pend_tys_def:
  (pend_tys cx (n:num) [] st = st) ∧
  (pend_tys cx n ((q, pd)::r) st =
     let sd = pend_strand pd in
       if sd.sobj ≠ n then pend_tys cx n r st
       else
         (let st1 = strand_ty cx sd (pend_tin pd) st in
            pend_tys cx n r
              (if LENGTH st.cerrs < LENGTH st1.cerrs then
                 cerr (concat [«the strand »; sd.shand; «#»; num_to_str sd.slbl; « (request »;
                               num_to_str q; «) would not be typed»]) st1
               else st1)))
End

(* the fields: a value of the declared type; a field that holds a function is typed from its code *)
Definition flds_ty_def:
  (flds_ty cx tys [] st = st) ∧
  (flds_ty cx tys ((x, v)::r) st =
     flds_ty cx tys r
       (case ALOOKUP tys x of
          NONE => cerr (strcat «a field that is not declared: » x) st
        | SOME t =>
            if vcheck cx.xds t v then st
            else
              (let (tv, st1) = ty_of_v cx v st in
               let st2 = uni cx.xds st1 tv t in
                 if LENGTH st.cerrs < LENGTH st2.cerrs then
                   cerr (strcat «the field would not be typed: » x) st2
                 else st2)))
End

(* A live object under (possibly new) members ms: the members, the fields it has, and every
   suspended strand, typed together.  This is the check an upgrade, an arm and a filled hole
   must pass, and the check `image_errs` (resKernelScript.sml) makes of a whole image. *)
Definition live_obj_def:
  live_obj ds funs (n:num) c ps is ms flds pend st =
    let (cx, st1) = obj_cx ds funs ps is ms st in
    let miss = (if has_any ms then [] else missing ds ms is) in
    let st2 = (if NULL miss then st1
               else cerr (concat [«object »; c; « has no handler for »; str_join «, » miss]) st1) in
      pend_tys cx n pend (flds_ty cx (ps ++ state_fields ms) flds st2)
End
