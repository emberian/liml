(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the concrete syntax.  A lexer, a parser from text to rexp and a
  printer from rexp to text (design/LANGUAGE.md section 2).  Text is also
  the wire and snapshot form of code (resCodecScript.sml), so the round
  trip  parse (print e) = e  is what makes "code is data that can be sent,
  stored and restored" true; it is stated at the end.

  The parser threads no error value: a failure replaces the remaining
  tokens by [TErr message], which every later expectation passes on, so
  the caller sees one message or the empty rest.  Every parsing function
  takes a depth bound as its first argument, which is its termination
  argument.
*)
Theory resText
Ancestors
  mlstring integer resBase resSyntax
Libs
  preamble resTermLib

Datatype:
  tok = TId mlstring | TCon mlstring | TInt num | TStr mlstring | TSym mlstring
      | TTv mlstring | TAsk num | TErr mlstring
End

(* ---- lexer ---- *)

Definition span_w_def:
  (span_w p [] = ([], [])) ∧
  (span_w p (c::r) =
     if p c then (let (a, b) = span_w p r in (c::a, b)) else ([], c::r))
End

Definition is_idc_def:
  is_idc c ⇔ is_alpha c ∨ is_digit c ∨ ORD c = 39
End

Definition skip_line_def:
  (skip_line [] = []) ∧
  (skip_line (c::r) = if ORD c = 10 then r else skip_line r)
End

Definition lex_str_def:
  (lex_str [] acc = (REVERSE acc, [])) ∧
  (lex_str (c::r) acc =
     if ORD c = 34 then (REVERSE acc, r)
     else if ORD c = 92 then
       (case r of
          [] => (REVERSE acc, [])
        | (d::r2) =>
            if is_digit d then
              (case r2 of
                 (d2::d3::r3) => lex_str r3 (CHR (digs_num 0 [d; d2; d3] MOD 256) :: acc)
               | _ => (REVERSE acc, []))
            else if ORD d = 110 then lex_str r2 (CHR 10 :: acc)
            else if ORD d = 116 then lex_str r2 (CHR 9 :: acc)
            else lex_str r2 (d :: acc))
     else lex_str r (c :: acc))
End

Definition sym2_def:
  sym2 c d ⇔
    (ORD c = 61 ∧ ORD d = 62) ∨      (* => *)
    (ORD c = 58 ∧ ORD d = 61) ∨      (* := *)
    (ORD c = 60 ∧ ORD d = 124) ∨     (* <| *)
    (ORD c = 124 ∧ ORD d = 62) ∨     (* |> *)
    (ORD c = 45 ∧ ORD d = 62) ∨      (* -> *)
    (ORD c = 60 ∧ ORD d = 61) ∨      (* <= *)
    (ORD c = 62 ∧ ORD d = 61) ∨      (* >= *)
    (ORD c = 60 ∧ ORD d = 62) ∨      (* <> *)
    (ORD c = 58 ∧ ORD d = 58) ∨      (* :: *)
    (ORD c = 43 ∧ ORD d = 61) ∨      (* += *)
    (ORD c = 46 ∧ ORD d = 46) ∨      (* .. *)
    (ORD c = 58 ∧ ORD d = 62)        (* :> *)
End

Definition lex_sym_def:
  lex_sym c r =
    case r of
      [] => (implode [c], [])
    | (d::r2) => if sym2 c d then (implode [c; d], r2) else (implode [c], r)
End

(* n counts the asks of the member being read; it becomes the label of each *)
Definition lex_def:
  (lex 0 cs (n:num) acc = REVERSE acc) ∧
  (lex (SUC k) cs n acc =
     case cs of
       [] => REVERSE acc
     | (c::r) =>
         if is_space c then lex k r n acc
         else if ORD c = 45 ∧ (case r of [] => F | (d::r2) => ORD d = 45) then
           lex k (skip_line r) n acc
         else if is_digit c then
           (let (ds, rest) = span_w is_digit (c::r) in
              lex k rest n (TInt (digs_num 0 ds) :: acc))
         else if is_alpha c then
           (let (ws, rest) = span_w is_idc (c::r) in
            let w = implode ws in
              if is_upper c then lex k rest n (TCon w :: acc)
              else if w = «ask» then lex k rest (n + 1) (TAsk (n + 1) :: acc)
              else if w = «on» ∨ w = «fun» ∨ w = «arm» then lex k rest 0 (TId w :: acc)
              else lex k rest n (TId w :: acc))
         else if ORD c = 34 then
           (let (s, rest) = lex_str r [] in lex k rest n (TStr (implode s) :: acc))
         else if ORD c = 39 then
           (let (ws, rest) = span_w is_idc r in lex k rest n (TTv (implode (c::ws)) :: acc))
         else
           (let (s, rest) = lex_sym c r in lex k rest n (TSym s :: acc)))
End

Definition lex_text_def:
  lex_text s = lex (strlen s + 1) (explode s) 0 []
End

(* ---- token helpers ---- *)

Definition kwds_def:
  kwds = [«fn»; «let»; «in»; «case»; «of»; «if»; «then»; «else»; «raise»; «handle»;
          «orelse»; «andalso»; «tell»; «new»; «spawn»; «restrict»; «to»; «tag»; «check»;
          «as»; «prim»; «self»; «defer»; «div»; «mod»; «datatype»; «interface»; «fun»;
          «object»; «state»; «on»; «via»; «arm»; «query»; «prop»; «eval»; «not»;
          «latest»; «any»; «ordered»]
End

Definition is_kwd_def:
  is_kwd x ⇔ MEM x kwds
End

Definition perr_def:
  perr m ts = case ts of (TErr e :: r) => [TErr e] | _ => [TErr m]
End

Definition rest_def:
  rest ts = case ts of [] => [] | (t::r) => r
End

Definition is_sym_def:
  is_sym s ts ⇔ case ts of (TSym x :: r) => x = s | _ => F
End

Definition is_kw_def:
  is_kw s ts ⇔ case ts of (TId x :: r) => x = s | _ => F
End

Definition expect_def:
  expect s ts =
    case ts of
      (TSym x :: r) => if x = s then r else perr (strcat «expected » s) ts
    | _ => perr (strcat «expected » s) ts
End

Definition expect_kw_def:
  expect_kw s ts =
    case ts of
      (TId x :: r) => if x = s then r else perr (strcat «expected » s) ts
    | _ => perr (strcat «expected » s) ts
End

Definition opt_bar_def:
  opt_bar ts = if is_sym «|» ts then rest ts else ts
End

(* a name that is not a keyword *)
Definition p_name_def:
  p_name ts =
    case ts of
      (TId x :: r) => if is_kwd x then («?», perr «expected a name» ts) else (x, r)
    | (TCon x :: r) => (x, r)
    | _ => («?», perr «expected a name» ts)
End

(* a selector or label: any word *)
Definition p_word_def:
  p_word ts =
    case ts of
      (TId x :: r) => (x, r)
    | (TCon x :: r) => (x, r)
    | _ => («?», perr «expected a name» ts)
End

(* f, or List.map *)
Definition p_qname_def:
  p_qname ts =
    case ts of
      (TCon c :: TSym s :: TId x :: r) =>
        if s = «.» then (concat [c; «.»; x], r) else (c, TSym s :: TId x :: r)
    | _ => p_name ts
End

Definition isort_ins_def:
  (isort_ins (k, v) [] = [(k, v)]) ∧
  (isort_ins (k, v) ((k1, v1)::r) =
     if str_lt k k1 then (k, v)::(k1, v1)::r else (k1, v1)::isort_ins (k, v) r)
End

Definition isort_def:
  (isort [] = []) ∧
  (isort (x::xs) = isort_ins x (isort xs))
End

(* ---- types ---- *)

(* the interface of a reference type: A, or A+B+C *)
Definition p_ref_name_def:
  (p_ref_name 0 ts = («?», perr «too many interfaces» ts)) ∧
  (p_ref_name (SUC k) ts =
     let (n, r) = p_name ts in
       if is_sym «+» r then (let (m, r2) = p_ref_name k (rest r) in (concat [n; «+»; m], r2))
       else (n, r))
End

Definition one_ty_def:
  one_ty args = case args of [a] => a | _ => TyTup args
End

(* postfix type constructors: int list option.  Its own definition: it calls nothing of p_ty *)
Definition p_ty_post_def:
  (p_ty_post 0 args ts = (one_ty args, perr «type too deep» ts)) ∧
  (p_ty_post (SUC k) args ts =
     case ts of
       (TId x :: r) =>
         if is_kwd x then (one_ty args, ts) else p_ty_post k [TyC x args] r
     | _ => (one_ty args, ts))
End

Definition p_ty_def:
  (p_ty 0 ts = (TyTup [], perr «type too deep» ts)) ∧
  (p_ty (SUC k) ts =
     let (a, r) = p_ty_tup k ts in
       if is_sym «->» r then (let (b, r2) = p_ty k (rest r) in (TyFun a b, r2))
       else (a, r)) ∧
  (p_ty_tup 0 ts = (TyTup [], perr «type too deep» ts)) ∧
  (p_ty_tup (SUC k) ts =
     let (a, r) = p_ty_app k ts in
       if is_sym «*» r then (let (bs, r2) = p_ty_stars k (rest r) in (TyTup (a::bs), r2))
       else (a, r)) ∧
  (p_ty_stars 0 ts = ([], perr «type too deep» ts)) ∧
  (p_ty_stars (SUC k) ts =
     let (a, r) = p_ty_app k ts in
       if is_sym «*» r then (let (bs, r2) = p_ty_stars k (rest r) in (a::bs, r2))
       else ([a], r)) ∧
  (p_ty_app 0 ts = (TyTup [], perr «type too deep» ts)) ∧
  (p_ty_app (SUC k) ts =
     let (a, r) = p_ty_atom k ts in p_ty_post k [a] r) ∧
  (p_ty_atom 0 ts = (TyTup [], perr «type too deep» ts)) ∧
  (p_ty_atom (SUC k) ts =
     case ts of
       (TTv a :: r) => (TyC a [], r)
     | (TCon x :: r) => (TyC x [], r)
     | (TId x :: r) =>
         if x = «ref» then (let (n, r2) = p_ref_name k r in (TyRef n, r2))
         else if x = «code» then (let (n, r2) = p_name r in (TyC «code» [TyC n []], r2))
         else if x = «unit» then (TyTup [], r)
         else if is_kwd x then (TyTup [], perr «expected a type» ts)
         else (TyC x [], r)
     | (TSym s :: r) =>
         if s = «(» then
           (if is_sym «)» r then (TyTup [], rest r)
            else
              (let (a, r2) = p_ty k r in
                 if is_sym «,» r2 then
                   (let (bs, r3) = p_ty_commas k (rest r2) in
                      p_ty_post k (a::bs) (expect «)» r3))
                 else (a, expect «)» r2)))
         else if s = «{» then
           (let (fs, r2) = p_ty_fields k r in (TyRec (isort fs), expect «}» r2))
         else (TyTup [], perr «expected a type» ts)
     | _ => (TyTup [], perr «expected a type» ts)) ∧
  (p_ty_commas 0 ts = ([], perr «type too deep» ts)) ∧
  (p_ty_commas (SUC k) ts =
     let (a, r) = p_ty k ts in
       if is_sym «,» r then (let (bs, r2) = p_ty_commas k (rest r) in (a::bs, r2))
       else ([a], r)) ∧
  (p_ty_fields 0 ts = ([], perr «type too deep» ts)) ∧
  (p_ty_fields (SUC k) ts =
     let (n, r) = p_word ts in
     let (t, r2) = p_ty k (expect «:» r) in
       if is_sym «,» r2 then (let (fs, r3) = p_ty_fields k (rest r2) in ((n, t)::fs, r3))
       else ([(n, t)], r2))
Termination
  fuel_tac
End

(* x : ty, ...  up to a closing parenthesis *)
Definition p_params_def:
  (p_params 0 ts = ([], perr «too many parameters» ts)) ∧
  (p_params (SUC k) ts =
     if is_sym «)» ts then ([], ts)
     else
       (let (n, r) = p_name ts in
        let (t, r2) = p_ty k (expect «:» r) in
          if is_sym «,» r2 then (let (ps, r3) = p_params k (rest r2) in ((n, t)::ps, r3))
          else ([(n, t)], r2)))
End

(* ---- patterns ---- *)

Definition starts_patom_def:
  starts_patom ts ⇔
    case ts of
      (TId x :: r) => ¬is_kwd x
    | (TCon x :: r) => T
    | (TInt n :: r) => T
    | (TStr s :: r) => T
    | (TSym s :: r) => s = «(» ∨ s = «[» ∨ s = «~»
    | _ => F
End

Definition plist_def:
  (plist [] = PCon «Nil» []) ∧
  (plist (p::ps) = PCon «Cons» [PTup [p; plist ps]])
End

Definition p_pat_def:
  (p_pat 0 ts = (PWild, perr «pattern too deep» ts)) ∧
  (p_pat (SUC k) ts =
     let (a, r) = p_pat_app k ts in
       if is_sym «::» r then
         (let (b, r2) = p_pat k (rest r) in (PCon «Cons» [PTup [a; b]], r2))
       else (a, r)) ∧
  (p_pat_app 0 ts = (PWild, perr «pattern too deep» ts)) ∧
  (p_pat_app (SUC k) ts =
     case ts of
       (TCon c :: r) =>
         if starts_patom r then (let (a, r2) = p_pat_atom k r in (PCon c [a], r2))
         else (PCon c [], r)
     | _ => p_pat_atom k ts) ∧
  (p_pat_atom 0 ts = (PWild, perr «pattern too deep» ts)) ∧
  (p_pat_atom (SUC k) ts =
     case ts of
       (TId x :: r) =>
         if x = «_» then (PWild, r)
         else if is_kwd x then (PWild, perr «expected a pattern» ts)
         else (PVar x, r)
     | (TCon c :: r) => (PCon c [], r)
     | (TInt n :: r) => (PLit (LInt (n2i n)), r)
     | (TStr s :: r) => (PLit (LStr s), r)
     | (TSym s :: r) =>
         if s = «(» then
           (if is_sym «)» r then (PTup [], rest r)
            else
              (let (a, r2) = p_pat k r in
                 if is_sym «,» r2 then
                   (let (bs, r3) = p_pat_commas k (rest r2) in (PTup (a::bs), expect «)» r3))
                 else (a, expect «)» r2)))
         else if s = «[» then
           (if is_sym «]» r then (PCon «Nil» [], rest r)
            else (let (ps, r2) = p_pat_commas k r in (plist ps, expect «]» r2)))
         else if s = «~» then
           (case r of
              (TInt n :: r2) => (PLit (LInt (isub 0 (n2i n))), r2)
            | _ => (PWild, perr «expected a pattern» ts))
         else (PWild, perr «expected a pattern» ts)
     | _ => (PWild, perr «expected a pattern» ts)) ∧
  (p_pat_commas 0 ts = ([], perr «pattern too deep» ts)) ∧
  (p_pat_commas (SUC k) ts =
     let (a, r) = p_pat k ts in
       if is_sym «,» r then (let (bs, r2) = p_pat_commas k (rest r) in (a::bs, r2))
       else ([a], r))
Termination
  fuel_tac
End

(* the parameters of a function: atomic patterns up to `=` *)
Definition p_patoms_def:
  (p_patoms 0 ts = ([], perr «too many parameters» ts)) ∧
  (p_patoms (SUC k) ts =
     if is_sym «=» ts then ([], ts)
     else
       (case ts of
          [] => ([], perr «expected =» ts)
        | (TErr e :: r) => ([], ts)
        | _ =>
            (let (p, r) = p_pat_atom k ts in
             let (ps, r2) = p_patoms k r in (p::ps, r2))))
End

(* ---- declarations that contain no expression ---- *)

Definition p_tvlist_def:
  (p_tvlist 0 ts = ([], perr «too many type variables» ts)) ∧
  (p_tvlist (SUC k) ts =
     case ts of
       (TTv a :: r) =>
         if is_sym «,» r then (let (vs, r2) = p_tvlist k (rest r) in (a::vs, r2))
         else ([a], r)
     | _ => ([], perr «expected a type variable» ts))
End

Definition p_tyvars_def:
  p_tyvars k ts =
    case ts of
      (TTv a :: r) => ([a], r)
    | (TSym s :: TTv a :: r) =>
        if s = «(» then (let (vs, r2) = p_tvlist k (TTv a :: r) in (vs, expect «)» r2))
        else ([], ts)
    | _ => ([], ts)
End

Definition p_ctors_def:
  (p_ctors 0 ts = ([], F, perr «too many constructors» ts)) ∧
  (p_ctors (SUC k) ts =
     case ts of
       (TSym s :: r) =>
         if s = «..» then ([], T, r) else ([], F, perr «expected a constructor» ts)
     | (TCon c :: r) =>
         (let (targs, r2) =
            (if is_kw «of» r then (let (t, r3) = p_ty k (rest r) in ([t], r3)) else ([], r)) in
            if is_sym «|» r2 then
              (let (cs, opn, r3) = p_ctors k (rest r2) in ((c, targs)::cs, opn, r3))
            else ([(c, targs)], F, r2))
     | _ => ([], F, perr «expected a constructor» ts))
End

Definition p_data_def:
  p_data k ts =
    let (vs, r) = p_tyvars k ts in
    let (n, r2) = p_name r in
      if is_sym «+=» r2 then
        (case rest r2 of
           (TCon c :: r3) =>
             if is_kw «of» r3 then
               (let (t, r4) = p_ty k (rest r3) in (ENode (NExt n c [t]) [], r4))
             else (ENode (NExt n c []) [], r3)
         | r3 => (ENode NTup [], perr «expected a constructor» r3))
      else
        (let (cs, opn, r3) = p_ctors k (opt_bar (expect «=» r2)) in
           (ENode (NData n vs cs opn) [], r3))
End

Definition skip_mode_def:
  skip_mode ts =
    case ts of
      (TId x :: r) => if x = «latest» ∨ x = «any» ∨ x = «ordered» then r else ts
    | _ => ts
End

Definition p_sel_def:
  p_sel k q ts =
    let (m, r) = p_word ts in
    let (a, r2) = p_ty_tup k (expect «:» r) in
    let (b, r3) = p_ty_tup k (expect «->» r2) in
      (SSel m q a b, skip_mode r3)
End

Definition p_sig_def:
  p_sig k ts =
    case ts of
      (TId x :: TSym s :: r) =>
        if s = «:» then p_sel k F ts
        else (SProp «?» (TyTup []), perr «expected a selector» ts)
    | (TId x :: r) =>
        if x = «prop» then
          (let (n, r2) = p_word r in
           let (t, r3) = p_ty k (expect «:» r2) in (SProp n t, r3))
        else if x = «query» then p_sel k T r
        else p_sel k F ts
    | _ => p_sel k F ts
End

Definition p_sigs_def:
  (p_sigs 0 ts = ([], perr «too many selectors» ts)) ∧
  (p_sigs (SUC k) ts =
     if is_sym «}» ts then ([], ts)
     else
       (let (s, r) = p_sig k ts in
          if is_sym «;» r then (let (ss, r2) = p_sigs k (rest r) in (s::ss, r2))
          else ([s], r)))
End

Definition p_iface_def:
  p_iface k ts =
    let (n, r) = p_name ts in
    let (ss, r2) = p_sigs k (expect «{» (expect «=» r)) in
      (ENode (NIface n ss) [], expect «}» r2)
End

Definition p_plus_names_def:
  (p_plus_names 0 ts = ([], perr «too many interfaces» ts)) ∧
  (p_plus_names (SUC k) ts =
     let (n, r) = p_name ts in
       if is_sym «+» r then (let (ns, r2) = p_plus_names k (rest r) in (n::ns, r2))
       else ([n], r))
End

(* ---- expressions and members ---- *)

Definition ebad_def:
  ebad = ELit (LInt 0)
End

Definition eunit_def:
  eunit = ENode NTup []
End

Definition eif_def:
  eif c a b = ECase c [(PCon «True» [], a); (PCon «False» [], b)]
End

Definition binop_def:
  binop nm a b = ENode (NPrim nm) [a; b]
End

Definition econs_def:
  econs a b = ENode (NCon «Cons») [ENode NTup [a; b]]
End

Definition elist_def:
  (elist [] = ENode (NCon «Nil») []) ∧
  (elist (x::xs) = econs x (elist xs))
End

Definition mk_rec_def:
  mk_rec fs = let s = isort fs in ENode (NRec (MAP FST s)) (MAP SND s)
End

Definition cmp_op_def:
  cmp_op ts =
    case ts of
      (TSym s :: r) =>
        if s = «=» then SOME «eq» else if s = «<>» then SOME «ne»
        else if s = «<» then SOME «lt» else if s = «<=» then SOME «le»
        else if s = «>» then SOME «gt» else if s = «>=» then SOME «ge» else NONE
    | _ => NONE
End

Definition add_op_def:
  add_op ts =
    case ts of
      (TSym s :: r) =>
        if s = «+» then SOME «add» else if s = «-» then SOME «sub»
        else if s = «^» then SOME «cat» else NONE
    | _ => NONE
End

Definition mul_op_def:
  mul_op ts =
    case ts of
      (TSym s :: r) => if s = «*» then SOME «mul» else NONE
    | (TId x :: r) => if x = «div» then SOME «div» else if x = «mod» then SOME «mod» else NONE
    | _ => NONE
End

Definition starts_atom_def:
  starts_atom ts ⇔
    case ts of
      (TId x :: r) => x = «self» ∨ x = «defer» ∨ ¬is_kwd x
    | (TCon x :: r) => T
    | (TInt n :: r) => T
    | (TStr s :: r) => T
    | (TSym s :: r) => s = «(» ∨ s = «[» ∨ s = «{» ∨ s = «<|» ∨ s = «~» ∨ s = «?» ∨ s = «#»
    | _ => F
End

Definition is_item_def:
  is_item ts ⇔
    case ts of
      (TId x :: r) =>
        x = «fun» ∨ x = «state» ∨ x = «on» ∨ x = «arm» ∨ x = «datatype» ∨
        x = «interface» ∨ x = «object»
    | _ => F
End

Definition mk_send_def:
  mk_send lbl m t arg =
    case lbl of SOME n => ENode (NAsk n m) [t; arg] | NONE => ENode (NTell m) [t; arg]
End

Definition mk_sendv_def:
  mk_sendv lbl t se arg =
    case lbl of SOME n => ENode (NAskV n) [t; se; arg] | NONE => ENode NTellV [t; se; arg]
End

(* projections after an atom: e.l.m.  Its own definition: it calls nothing of p_exp *)
Definition p_post_def:
  (p_post 0 a ts = (a, perr «expression too deep» ts)) ∧
  (p_post (SUC k) a ts =
     case ts of
       (TSym s :: TId l :: r) =>
         if s = «.» then p_post k (ENode (NProj l) [a]) r else (a, ts)
     | _ => (a, ts))
End

Definition p_exp_def:
  (p_exp 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_exp (SUC k) ts =
     case ts of
       (TId x :: r) =>
         if x = «fn» then
           (let (p, r2) = p_pat k r in
            let (b, r3) = p_exp k (expect «=>» r2) in (EFn p b, r3))
         else if x = «let» then
           (let (p, r2) = p_pat k r in
            let (a, r3) = p_exp k (expect «=» r2) in
            let (b, r4) = p_exp k (expect_kw «in» r3) in (ELet p a b, r4))
         else if x = «case» then
           (let (s, r2) = p_exp k r in
            let (arms, r3) = p_arms k (opt_bar (expect_kw «of» r2)) in (ECase s arms, r3))
         else if x = «if» then
           (let (c, r2) = p_exp k r in
            let (a, r3) = p_exp k (expect_kw «then» r2) in
            let (b, r4) = p_exp k (expect_kw «else» r3) in (eif c a b, r4))
         else if x = «raise» then
           (let (a, r2) = p_exp k r in (ENode NRaise [a], r2))
         else p_hand k ts
     | _ => p_hand k ts) ∧
  (p_hand 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_hand (SUC k) ts =
     let (a, r) = p_asg k ts in
       if is_kw «handle» r then
         (let (arms, r2) = p_arms k (opt_bar (rest r)) in (EHandle a arms, r2))
       else if is_sym «:>» r then
         (let (t, r2) = p_ty k (rest r) in (ENode (NCast t) [a], r2))
       else (a, r)) ∧
  (p_asg 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_asg (SUC k) ts =
     case ts of
       (TId x :: TSym s :: r) =>
         if s = «:=» ∧ ¬is_kwd x then
           (let (a, r2) = p_exp k r in (ENode (NAssign x) [a], r2))
         else p_bang k ts
     | _ => p_bang k ts) ∧
  (p_bang 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_bang (SUC k) ts =
     let (a, r) = p_or k ts in
       if is_sym «!» r then
         (let (m, r2) = p_word (rest r) in
          let (arg, r3) = p_parg k r2 in (ENode (NTell m) [a; arg], r3))
       else (a, r)) ∧
  (p_parg 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_parg (SUC k) ts =
     let r = expect «(» ts in
       if is_sym «)» r then (eunit, rest r)
       else
         (let (es, r2) = p_commas k r in
            ((case es of [e] => e | _ => ENode NTup es), expect «)» r2))) ∧
  (p_pargs 0 ts = ([], perr «expression too deep» ts)) ∧
  (p_pargs (SUC k) ts =
     let r = expect «(» ts in
       if is_sym «)» r then ([], rest r)
       else (let (es, r2) = p_commas k r in (es, expect «)» r2))) ∧
  (p_commas 0 ts = ([], perr «expression too deep» ts)) ∧
  (p_commas (SUC k) ts =
     let (a, r) = p_exp k ts in
       if is_sym «,» r then (let (bs, r2) = p_commas k (rest r) in (a::bs, r2))
       else ([a], r)) ∧
  (p_or 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_or (SUC k) ts =
     let (a, r) = p_and k ts in
       if is_kw «orelse» r then
         (let (b, r2) = p_or k (rest r) in (eif a (ENode (NCon «True») []) b, r2))
       else (a, r)) ∧
  (p_and 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_and (SUC k) ts =
     let (a, r) = p_cmp k ts in
       if is_kw «andalso» r then
         (let (b, r2) = p_and k (rest r) in (eif a b (ENode (NCon «False») []), r2))
       else (a, r)) ∧
  (p_cmp 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_cmp (SUC k) ts =
     let (a, r) = p_cons k ts in
       (case cmp_op r of
          NONE => (a, r)
        | SOME nm => (let (b, r2) = p_cons k (rest r) in (binop nm a b, r2)))) ∧
  (p_cons 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_cons (SUC k) ts =
     let (a, r) = p_add k ts in
       if is_sym «::» r then (let (b, r2) = p_cons k (rest r) in (econs a b, r2))
       else if is_sym «@» r then
         (let (b, r2) = p_cons k (rest r) in (binop «append» a b, r2))
       else (a, r)) ∧
  (p_add 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_add (SUC k) ts = let (a, r) = p_mul k ts in p_add_l k a r) ∧
  (p_add_l 0 a ts = (a, perr «expression too deep» ts)) ∧
  (p_add_l (SUC k) a ts =
     case add_op ts of
       NONE => (a, ts)
     | SOME nm => (let (b, r) = p_mul k (rest ts) in p_add_l k (binop nm a b) r)) ∧
  (p_mul 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_mul (SUC k) ts = let (a, r) = p_app k ts in p_mul_l k a r) ∧
  (p_mul_l 0 a ts = (a, perr «expression too deep» ts)) ∧
  (p_mul_l (SUC k) a ts =
     case mul_op ts of
       NONE => (a, ts)
     | SOME nm => (let (b, r) = p_app k (rest ts) in p_mul_l k (binop nm a b) r)) ∧
  (p_app 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_app (SUC k) ts =
     case ts of
       (TAsk n :: r) =>
         (let (lbl, r1) =
            (case r of
               (TSym s :: TInt m :: r9) => if s = «#» then (m, r9) else (n, r)
             | _ => (n, r)) in
          let (t, r2) = p_atom0 k r1 in p_send k (SOME lbl) t r2)
     | (TCon c :: r) =>
         if is_sym «.» r then (let (f, r2) = p_atom k ts in p_app_l k f r2)
         else if starts_atom r then
           (let (a, r2) = p_atom k r in (ENode (NCon c) [a], r2))
         else (let (f, r2) = p_atom k ts in p_app_l k f r2)
     | (TId x :: r) =>
         if x = «tell» then (let (t, r2) = p_atom0 k r in p_send k NONE t r2)
         else if x = «new» then
           (let (c, r2) = p_name r in
            let (es, r3) = p_pargs k r2 in (ENode (NNew c) es, r3))
         else if x = «spawn» then
           (let (c, r2) = p_atom k r in
            let (es, r3) = p_pargs k r2 in (ENode NSpawn (c::es), r3))
         else if x = «restrict» then
           (let (t, r2) = p_atom k r in
            let (j, r3) = p_name (expect_kw «to» r2) in
              if is_kw «tag» r3 then
                (let (g, r4) = p_atom k (rest r3) in (ENode (NRestrict j) [t; g], r4))
              else (ENode (NRestrict j) [t; ELit (LInt 0)], r3))
         else if x = «check» then
           (let (a, r2) = p_atom k r in
            let (c, r3) = p_name (expect_kw «as» r2) in (ENode (NCheck c) [a], r3))
         else if x = «prim» then
           (let (f, r2) = p_word r in
            let (es, r3) = p_pargs k r2 in (ENode (NPrim f) es, r3))
         else if x = «eval» then
           (let (a, r2) = p_atom k r in
            let (b, r3) = p_atom k r2 in
            let (c, r4) = p_atom k r3 in (ENode NEval [a; b; c], r4))
         else if x = «not» then
           (let (a, r2) = p_atom k r in (ENode (NPrim «not») [a], r2))
         else (let (f, r2) = p_atom k ts in p_app_l k f r2)
     | _ => (let (f, r2) = p_atom k ts in p_app_l k f r2)) ∧
  (p_app_l 0 f ts = (f, perr «expression too deep» ts)) ∧
  (p_app_l (SUC k) f ts =
     if starts_atom ts then
       (let (a, r) = p_atom k ts in p_app_l k (ENode NApp [f; a]) r)
     else (f, ts)) ∧
  (p_send 0 lbl t ts = (ebad, perr «expression too deep» ts)) ∧
  (p_send (SUC k) lbl t ts =
     let r = expect «.» ts in
       (case r of
          (TSym s :: r2) =>
            if s = «[» then
              (let (se, r3) = p_exp k r2 in
               let (arg, r4) = p_parg k (expect «]» r3) in (mk_sendv lbl t se arg, r4))
            else (ebad, perr «expected a selector» r)
        | (TErr e :: r2) => (ebad, r)
        | _ =>
            (let (m, r2) = p_word r in
               if is_sym «(» r2 then
                 (let (arg, r3) = p_parg k r2 in (mk_send lbl m t arg, r3))
               else p_send k lbl (ENode (NProj m) [t]) r2))) ∧
  (p_atom 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_atom (SUC k) ts = let (a, r) = p_atom0 k ts in p_post k a r) ∧
  (p_atom0 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_atom0 (SUC k) ts =
     case ts of
       (TInt n :: r) => (ELit (LInt (n2i n)), r)
     | (TStr s :: r) => (ELit (LStr s), r)
     | (TCon c :: r) =>
         (case r of
            (TSym s :: TId x :: r2) =>
              if s = «.» then (EVar (concat [c; «.»; x]), r2) else (ENode (NCon c) [], r)
          | _ => (ENode (NCon c) [], r))
     | (TId x :: r) =>
         if x = «self» then (ENode NSelf [], r)
         else if x = «defer» then (ENode NDefer [], r)
         else if is_kwd x then (ebad, perr (strcat «unexpected » x) ts)
         else (EVar x, r)
     | (TSym s :: r) =>
         if s = «(» then
           (if is_sym «)» r then (eunit, rest r)
            else
              (let (a, r2) = p_exp k r in
                 if is_sym «,» r2 then
                   (let (bs, r3) = p_commas k (rest r2) in (ENode NTup (a::bs), expect «)» r3))
                 else if is_sym «;» r2 then
                   (let (b, r3) = p_seq k (rest r2) in (ENode NSeq [a; b], expect «)» r3))
                 else (a, expect «)» r2)))
         else if s = «[» then
           (if is_sym «]» r then (ENode (NCon «Nil») [], rest r)
            else (let (es, r2) = p_commas k r in (elist es, expect «]» r2)))
         else if s = «{» then
           (let (fs, r2) = p_fields k r in (mk_rec fs, expect «}» r2))
         else if s = «<|» then
           (let (q, r2) = p_quoted k r in (EQuote q, expect «|>» r2))
         else if s = «~» then
           (case r of
              (TInt n :: r2) => (ELit (LInt (isub 0 (n2i n))), r2)
            | _ => (let (a, r2) = p_atom k r in (EAnti a, r2)))
         else if s = «?» then
           (let (h, r2) = p_name r in
            let (t, r3) = p_ty k (expect «:» r2) in (EHole h t, r3))
         else if s = «#» then
           (let (i, r2) = p_name r in
            let (m, r3) = p_word (expect «.» r2) in (ENode (NSel i m) [], r3))
         else (ebad, perr «expected an expression» ts)
     | _ => (ebad, perr «expected an expression» ts)) ∧
  (p_seq 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_seq (SUC k) ts =
     let (a, r) = p_exp k ts in
       if is_sym «;» r then (let (b, r2) = p_seq k (rest r) in (ENode NSeq [a; b], r2))
       else (a, r)) ∧
  (p_fields 0 ts = ([], perr «expression too deep» ts)) ∧
  (p_fields (SUC k) ts =
     let (n, r) = p_word ts in
     let (e, r2) = p_exp k (expect «=» r) in
       if is_sym «,» r2 then (let (fs, r3) = p_fields k (rest r2) in ((n, e)::fs, r3))
       else ([(n, e)], r2)) ∧
  (p_arms 0 ts = ([], perr «expression too deep» ts)) ∧
  (p_arms (SUC k) ts =
     let (p, r) = p_pat k ts in
     let (e, r2) = p_exp k (expect «=>» r) in
       if is_sym «|» r2 then (let (arms, r3) = p_arms k (rest r2) in ((p, e)::arms, r3))
       else ([(p, e)], r2)) ∧
  (p_quoted 0 ts = (ebad, perr «expression too deep» ts)) ∧
  (p_quoted (SUC k) ts = if is_item ts then p_item k ts else p_exp k ts) ∧
  (p_item 0 ts = (ebad, perr «declaration too deep» ts)) ∧
  (p_item (SUC k) ts =
     case ts of
       (TId x :: r) =>
         if x = «fun» then
           (let (f, r2) = p_qname r in
            let (ps, r3) = p_patoms k r2 in
            let (b, r4) = p_exp k (expect «=» r3) in
              (ENode (NMFun f ps) [b], r4))
         else if x = «state» then
           (let (n, r2) = p_name r in
            let (t, r3) = p_ty k (expect «:» r2) in
            let (e, r4) = p_exp k (expect «=» r3) in (ENode (NMState n t) [e], r4))
         else if x = «on» then
           (let (m, r2) = p_word r in
            let (p, r3) = p_pat_atom k r2 in
            let (v, r4) = (if is_kw «via» r3 then p_name (rest r3) else («», r3)) in
            let (b, r5) = p_exp k (expect «=» r4) in
              ((if m = «_» then ENode (NMAny p) [b] else ENode (NMOn m v p) [b]), r5))
         else if x = «arm» then
           (let (m, r2) = p_word r in
              (case expect «#» r2 of
                 (TInt n :: r3) =>
                   (let (p, r4) = p_pat k r3 in
                    let (b, r5) = p_exp k (expect «=» r4) in (ENode (NArm m n p) [b], r5))
               | r3 => (ebad, perr «expected a label» r3)))
         else if x = «datatype» then p_data k r
         else if x = «interface» then p_iface k r
         else if x = «object» then
           (let (c, r2) = p_name r in
            let (ps, r3) = p_params k (expect «(» r2) in
            let (is, r4) = p_plus_names k (expect «:» (expect «)» r3)) in
            let (ms, r5) = p_items k (expect «{» (expect «=» r4)) in
              (ENode (NObject c ps is) ms, expect «}» r5))
         else (ebad, perr «expected a declaration» ts)
     | _ => (ebad, perr «expected a declaration» ts)) ∧
  (p_items 0 ts = ([], perr «too many declarations» ts)) ∧
  (p_items (SUC k) ts =
     if is_item ts then
       (let (a, r) = p_item k ts in
        let (bs, r2) = p_items k r in (a::bs, r2))
     else ([], ts))
Termination
  fuel_tac
End

Definition tok_str_def:
  tok_str t =
    case t of
      TId x => x
    | TCon x => x
    | TInt n => num_to_str n
    | TStr s => «a string»
    | TSym s => s
    | TTv s => s
    | TAsk n => «ask»
    | TErr m => m
End

Definition err_of_def:
  err_of ts =
    case ts of
      [] => «»
    | (TErr m :: r) => m
    | (t :: r) => strcat «unexpected » (tok_str t)
End

Definition pfuel_def:
  pfuel ts = 40 * LENGTH ts + 400
End

(* a program or an upgrade: declarations and members; the string is empty when it parsed *)
Definition parse_items_def:
  parse_items s =
    let ts = lex_text s in
    let (ds, r) = p_items (pfuel ts) ts in (ds, err_of r)
End

Definition parse_exp_def:
  parse_exp s =
    let ts = lex_text s in
    let (e, r) = p_quoted (pfuel ts) ts in (e, err_of r)
End

Definition parse_ty_def:
  parse_ty s =
    let ts = lex_text s in
    let (t, r) = p_ty (pfuel ts) ts in (t, err_of r)
End

(* ---- printer ---- *)

Definition paren_def:
  paren b s = if b then concat [«(»; s; «)»] else s
End

Definition esc_def:
  (esc [] = []) ∧
  (esc (c::r) =
     if ORD c = 34 then CHR 92 :: CHR 34 :: esc r
     else if ORD c = 92 then CHR 92 :: CHR 92 :: esc r
     else if ORD c = 10 then CHR 92 :: CHR 110 :: esc r
     else if ORD c < 32 ∨ 126 < ORD c then
       CHR 92 :: CHR (48 + ORD c DIV 100) :: CHR (48 + (ORD c DIV 10) MOD 10) ::
       CHR (48 + ORD c MOD 10) :: esc r
     else c :: esc r)
End

Definition pp_str_def:
  pp_str s = implode (CHR 34 :: esc (explode s) ++ [CHR 34])
End

Definition pp_lit_def:
  pp_lit l = case l of LInt i => int_to_str i | LStr s => pp_str s
End

Definition pp_ty_def:
  (pp_ty (l:num) (TyV n) = strcat «'_» (num_to_str n)) ∧
  (pp_ty l (TyC n args) =
     case args of
       [] => n
     | [a] => if n = «code» then strcat «code » (pp_ty 2 a)
              else concat [pp_ty 2 a; « »; n]
     | _ => concat [«(»; str_join «, » (pp_tys 0 args); «) »; n]) ∧
  (pp_ty l (TyFun a b) = paren (0 < l) (concat [pp_ty 1 a; « -> »; pp_ty 0 b])) ∧
  (pp_ty l (TyTup ts) =
     if NULL ts then «unit» else paren (1 < l) (str_join « * » (pp_tys 2 ts))) ∧
  (pp_ty l (TyRec fs) = concat [«{»; str_join «, » (pp_tfs fs); «}»]) ∧
  (pp_ty l (TyRef i) = strcat «ref » i) ∧
  (pp_tys l [] = []) ∧
  (pp_tys l (t::ts) = pp_ty l t :: pp_tys l ts) ∧
  (pp_tfs [] = []) ∧
  (pp_tfs ((n, t)::fs) = concat [n; « : »; pp_ty 0 t] :: pp_tfs fs)
Termination
  size_tac [1, 1, 0]
End

Definition pp_pat_def:
  (pp_pat (l:num) PWild = «_») ∧
  (pp_pat l (PVar x) = x) ∧
  (pp_pat l (PLit lit) = pp_lit lit) ∧
  (pp_pat l (PCon c ps) =
     case ps of
       [] => if c = «Nil» then «[]» else c
     | [PTup [a; b]] =>
         if c = «Cons» then paren (0 < l) (concat [pp_pat 1 a; « :: »; pp_pat 0 b])
         else paren (0 < l) (concat [c; « (»; pp_pat 0 a; «, »; pp_pat 0 b; «)»])
     | (p::r) => paren (0 < l) (concat [c; « »; pp_pat 2 p])) ∧
  (pp_pat l (PTup ps) = concat [«(»; str_join «, » (pp_pats ps); «)»]) ∧
  (pp_pats [] = []) ∧
  (pp_pats (p::ps) = pp_pat 0 p :: pp_pats ps)
Termination
  size_tac [1, 0]
End

Definition is_if_def:
  is_if arms ⇔
    case arms of
      [(PCon a [], x); (PCon b [], y)] => a = «True» ∧ b = «False»
    | _ => F
End

Definition infix_of_def:
  infix_of f =
    if f = «eq» then SOME (« = », 3:num) else if f = «ne» then SOME (« <> », 3)
    else if f = «lt» then SOME (« < », 3) else if f = «le» then SOME (« <= », 3)
    else if f = «gt» then SOME (« > », 3) else if f = «ge» then SOME (« >= », 3)
    else if f = «append» then SOME (« @ », 4)
    else if f = «add» then SOME (« + », 5) else if f = «sub» then SOME (« - », 5)
    else if f = «cat» then SOME (« ^ », 5)
    else if f = «mul» then SOME (« * », 6) else if f = «div» then SOME (« div », 6)
    else if f = «mod» then SOME (« mod », 6) else NONE
End

Definition pp_sig_def:
  pp_sig s =
    case s of
      SSel m q a b =>
        concat [(if q then «query » else «»); m; « : »; pp_ty 1 a; « -> »; pp_ty 1 b]
    | SProp n t => concat [«prop »; n; « : »; pp_ty 0 t]
End

Definition pp_ctor_def:
  pp_ctor (c, ts) =
    case ts of
      [] => c
    | (t::r) => concat [c; « of »; pp_ty 0 t]
End

Definition pp_param_def:
  pp_param (n, t) = concat [n; « : »; pp_ty 0 t]
End

Definition pp_tyvars_def:
  pp_tyvars vs =
    case vs of
      [] => «»
    | [a] => strcat a « »
    | _ => concat [«(»; str_join «, » vs; «) »]
End

(* the argument list of a send: () for unit, a tuple as itself, anything else in parentheses *)
Definition is_tup_def:
  is_tup e ⇔ case e of ENode NTup es => T | _ => F
End

Definition is_app_def:
  is_app e ⇔ case e of ENode NApp es => T | _ => F
End

Definition pp_def:
  (pp (l:num) (ELit lit) = pp_lit lit) ∧
  (pp l (EVar x) = x) ∧
  (pp l (EFn p b) = paren (0 < l) (concat [«fn »; pp_pat 0 p; « => »; pp 0 b])) ∧
  (pp l (ELet p a b) =
     paren (0 < l) (concat [«let »; pp_pat 0 p; « = »; pp 0 a; « in »; pp 0 b])) ∧
  (pp l (ECase s arms) =
     if is_if arms then
       (case arms of
          [(p1, a); (p2, b)] =>
            paren (0 < l) (concat [«if »; pp 0 s; « then »; pp 0 a; « else »; pp 0 b])
        | _ => «?»)
     else paren (0 < l) (concat [«case »; pp 0 s; « of »; str_join « | » (pp_arms arms)])) ∧
  (pp l (EHandle a arms) =
     paren (0 < l) (concat [pp 1 a; « handle »; str_join « | » (pp_arms arms)])) ∧
  (pp l (EHole h t) = concat [«(?»; h; « : »; pp_ty 0 t; «)»]) ∧
  (pp l (EQuote q) = concat [«<| »; pp 0 q; « |>»]) ∧
  (pp l (EAnti a) = strcat «~» (pp 8 a)) ∧
  (pp l (ENode tag es) =
     case tag of
       NCon c =>
         (case es of
            [] => if c = «Nil» then «[]» else c
          | [ENode NTup [a; b]] =>
              if c = «Cons» then paren (4 < l) (concat [pp 5 a; « :: »; pp 4 b])
              else paren (7 < l) (concat [c; « (»; pp 0 a; «, »; pp 0 b; «)»])
          | (a::r) => paren (7 < l) (concat [c; « »; pp 8 a]))
     | NTup => concat [«(»; str_join «, » (pp_list 0 es); «)»]
     | NRec ls => concat [«{»; str_join «, » (pp_recf ls es); «}»]
     | NProj f => (case es of [a] => concat [pp 8 a; «.»; f] | _ => «?»)
     | NApp =>
         (case es of
            [f; a] =>
              paren (7 < l) (concat [(if is_app f then pp 7 f else pp 8 f); « »; pp 8 a])
          | _ => «?»)
     | NSeq => (case es of [a; b] => concat [«(»; pp 0 a; «; »; pp 0 b; «)»] | _ => «?»)
     | NRaise => (case es of [a] => paren (0 < l) (strcat «raise » (pp 0 a)) | _ => «?»)
     | NAssign x => (case es of [a] => paren (0 < l) (concat [x; « := »; pp 0 a]) | _ => «?»)
     | NPrim f =>
         (case (infix_of f, es) of
            (SOME (opr, lv), [a; b]) =>
              if lv = 3 then paren (3 < l) (concat [pp 4 a; opr; pp 4 b])
              else if lv = 4 then paren (4 < l) (concat [pp 5 a; opr; pp 4 b])
              else if lv = 5 then paren (5 < l) (concat [pp 5 a; opr; pp 6 b])
              else paren (6 < l) (concat [pp 6 a; opr; pp 7 b])
          | _ =>
              (case es of
                 [a] => if f = «not» then paren (7 < l) (strcat «not » (pp 8 a))
                        else paren (7 < l) (concat [«prim »; f; « (»; pp 0 a; «)»])
               | _ => paren (7 < l)
                        (concat [«prim »; f; « (»; str_join «, » (pp_list 0 es); «)»])))
     | NAsk n m =>
         (case es of
            [t; a] => paren (7 < l) (concat [«ask#»; num_to_str n; « »; pp 8 t; «.»; m;
                                             (if is_tup a then pp 0 a else concat [«(»; pp 0 a; «)»])])
          | _ => «?»)
     | NAskV n =>
         (case es of
            [t; s; a] => paren (7 < l) (concat [«ask#»; num_to_str n; « »; pp 8 t; «.[»; pp 0 s; «]»;
                                                (if is_tup a then pp 0 a else concat [«(»; pp 0 a; «)»])])
          | _ => «?»)
     | NTell m =>
         (case es of
            [t; a] => paren (7 < l) (concat [«tell »; pp 8 t; «.»; m;
                                             (if is_tup a then pp 0 a else concat [«(»; pp 0 a; «)»])])
          | _ => «?»)
     | NTellV =>
         (case es of
            [t; s; a] => paren (7 < l) (concat [«tell »; pp 8 t; «.[»; pp 0 s; «]»;
                                                (if is_tup a then pp 0 a else concat [«(»; pp 0 a; «)»])])
          | _ => «?»)
     | NNew c => paren (7 < l) (concat [«new »; c; « (»; str_join «, » (pp_list 0 es); «)»])
     | NSpawn =>
         (case es of
            (c::args) => paren (7 < l) (concat [«spawn »; pp 8 c; « (»;
                                                str_join «, » (pp_list 0 args); «)»])
          | _ => «?»)
     | NRestrict j =>
         (case es of
            [t; g] => paren (7 < l) (concat [«restrict »; pp 8 t; « to »; j; « tag »; pp 8 g])
          | _ => «?»)
     | NCheck c => (case es of [a] => paren (7 < l) (concat [«check »; pp 8 a; « as »; c]) | _ => «?»)
     | NEval =>
         (case es of
            [a; b; c] => paren (7 < l) (concat [«eval »; pp 8 a; « »; pp 8 b; « »; pp 8 c])
          | _ => «?»)
     | NCast t => (case es of [a] => paren (0 < l) (concat [pp 1 a; « :> »; pp_ty 0 t]) | _ => «?»)
     | NSelf => «self»
     | NDefer => «defer»
     | NSel i m => concat [«#»; i; «.»; m]
     | NMState x t =>
         (case es of [e] => concat [«state »; x; « : »; pp_ty 0 t; « = »; pp 0 e] | _ => «?»)
     | NMFun f ps =>
         (case es of
            [b] => concat [«fun »; f; « »; str_join « » (MAP (pp_pat 2) ps); « = »; pp 0 b]
          | _ => «?»)
     | NMOn m v p =>
         (case es of
            [b] => concat [«on »; m; « »; pp_pat 2 p;
                           (if v = «» then «» else strcat « via » v); « = »; pp 0 b]
          | _ => «?»)
     | NMAny p => (case es of [b] => concat [«on _ »; pp_pat 2 p; « = »; pp 0 b] | _ => «?»)
     | NArm m n p =>
         (case es of
            [b] => concat [«arm »; m; «#»; num_to_str n; « »; pp_pat 0 p; « = »; pp 0 b]
          | _ => «?»)
     | NData n vs cs opn =>
         concat [«datatype »; pp_tyvars vs; n; « = »;
                 str_join « | » (MAP pp_ctor cs ++ (if opn then [«..»] else []))]
     | NExt n c ts => concat [«datatype »; n; « += »; pp_ctor (c, ts)]
     | NIface n ss => concat [«interface »; n; « = { »; str_join « ; » (MAP pp_sig ss); « }»]
     | NObject c ps is =>
         concat [«object »; c; « (»; str_join «, » (MAP pp_param ps); «) : »;
                 str_join « + » is; « = {»; concat (pp_items es); implode [CHR 10]; «}»]) ∧
  (pp_list l [] = []) ∧
  (pp_list l (e::es) = pp l e :: pp_list l es) ∧
  (pp_recf ls [] = []) ∧
  (pp_recf ls (e::es) =
     case ls of
       [] => []
     | (n::ns) => concat [n; « = »; pp 0 e] :: pp_recf ns es) ∧
  (pp_arms [] = []) ∧
  (pp_arms ((p, e)::arms) = concat [pp_pat 0 p; « => »; pp 1 e] :: pp_arms arms) ∧
  (pp_items [] = []) ∧
  (pp_items (e::es) = implode [CHR 10; CHR 32; CHR 32] :: pp 0 e :: pp_items es)
Termination
  size_tac [1, 1, 1, 0, 0]
End

Definition pp_item_def:
  pp_item e = pp 0 e
End

(* a whole program, one declaration per paragraph *)
Definition pp_prog_def:
  pp_prog ds = str_join (implode [CHR 10; CHR 10]) (MAP pp_item ds)
End

