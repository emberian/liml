(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the evaluator (design/LANGUAGE.md section 6).  One strand is a CEK
  configuration; `step` moves it by one transition and says whether it
  runs on, finished, raised, asks, reached a hole, or met a constructor no
  arm reads.  Nothing here is recursive on the program: the frame stack is
  data, so a strand can stop after any step and be stored, sent in a
  snapshot, or typed against new code.

  A machine that would be stuck raises the exception `Wrong s`.  Type
  safety (resProofScript.sml, T2) is that a checked image never raises it.
*)
Theory resMachine
Ancestors
  mlstring integer resBase resSyntax resText resCodec resExt resCheck resReflect
Libs
  preamble

Datatype:
  stat = SRun
       | SDone rv
       | SFail rv
       | SAsk rv mlstring rv           (* target, selector, argument *)
       | SHole mlstring
       | SNoArm rv
End

Datatype:
  pres = PVal rv | PRaise rv | PNone
End

(* ---- the declarations every image starts with ---- *)

Definition kernel_src_def:
  kernel_src = concat [
    «datatype bool = True | False »;
    «datatype 'a option = None | Some of 'a »;
    «datatype 'a list = Nil | Cons of 'a * 'a list »;
    «datatype ('a, 'b) result = Ok of 'a | Err of 'b »;
    «datatype reason = Dead | NotAllowed | NotUnderstood | BadArg | NoPart | Raised of str | Severed | TooDeep »;
    «datatype exn = Fail of str | Refused of reason | Match | Bind | Div | Subscript | Wrong of str | .. »;
    «interface Any = { } »;
    «interface Port = { cmd : str -> unit } »;
    «interface Revoker = { revoke : unit -> unit ; rebind : ref Any -> ref Any } »;
    «interface Resolver = { resolve : value -> unit ; refuse : reason -> unit } »;
    «interface Ctl = { install : value -> unit ; mark : int -> unit ; speculate : unit -> unit ; »;
    «  enact : unit -> int ; drop : unit -> int ; query snapshot : unit -> str ; »;
    «  query faults : unit -> str list ; poke : unit -> unit ; »;
    «  query history : unit -> int ; query record : int -> str ; query held : unit -> (str * str) list ; revoke : int -> unit ; »;
    «  query objects : unit -> {class : str, id : int, it : ref Any, live : bool, meta : ref Meta} list ; »;
    «  query facets : unit -> {epoch : int, id : int, iface : str, kind : str, live : bool, obj : int, tag : int} list ; »;
    «  fork : unit -> ref Ctl ; fork_at : int -> ref Ctl ; query same : ref Any -> ref Any ; »;
    «  query cut : int -> int ; fork_cut : int -> ref Ctl ; join : (ref Ctl * ref Ctl) list -> unit ; »;
    «  query used : unit -> (int * int) list ; query sound : unit -> str list ; »;
    «  query branch : unit -> {broken : bool, fork : bool, held : int, peers : int} } »;
    «interface Meta = { query source : unit -> ast list ; query state : unit -> (str * value) list ; »;
    «  query pending : unit -> {detail : str, handler : str, id : int, kind : str, label : int} list ; »;
    «  query holds : unit -> value list ; check : ast list -> str list ; »;
    «  install : ast list -> (unit, str list) result ; fill : str * ast -> (unit, str list) result ; »;
    «  sever : int -> unit ; kill : unit -> unit ; set_state : str * value -> unit ; »;
    «  query strand : int -> {frames : str list, handler : str, vars : (str * value) list} ; »;
    «  resume : int * value -> unit } »;
    «fun List.map f l = case l of [] => [] | x :: r => f x :: List.map f r »;
    «fun List.app f l = case l of [] => () | x :: r => (f x; List.app f r) »;
    «fun List.length l = case l of [] => 0 | x :: r => 1 + List.length r »;
    «fun List.revonto l acc = case l of [] => acc | x :: r => List.revonto r (x :: acc) »;
    «fun List.rev l = List.revonto l [] »;
    «fun List.hd l = case l of x :: r => x | [] => raise Match »;
    «fun List.nth l n = case l of x :: r => if n = 0 then x else List.nth r (n - 1) | [] => raise Subscript »;
    «fun List.filter f l = case l of [] => [] | x :: r => if f x then x :: List.filter f r else List.filter f r »;
    «fun List.foldl f a l = case l of [] => a | x :: r => List.foldl f (f a x) r »;
    «fun List.exists f l = case l of [] => False | x :: r => if f x then True else List.exists f r »;
    «fun List.concat l = case l of [] => [] | x :: r => x @ List.concat r »;
    «fun Int.toString n = prim int_to_str (n) »;
    «fun find l k = case l of [] => None | (k1, v1) :: r => if k1 = k then Some v1 else find r k »;
    «fun put l k v = case l of [] => [(k, v)] | (k1, v1) :: r => if k1 = k then (k, v) :: r else (k1, v1) :: put r k v »;
    «fun del l k = case l of [] => [] | (k1, v1) :: r => if k1 = k then r else (k1, v1) :: del r k »]
End

Definition kernel_decls_def:
  kernel_decls = FST (parse_items kernel_src)
End

(* ---- values ---- *)

Definition vbool_def:
  vbool b = VCon (if b then «True» else «False») []
End

Definition vunit_def:
  vunit = VTup []
End

Definition vlist_def:
  (vlist [] = VCon «Nil» []) ∧
  (vlist (x::xs) = VCon «Cons» [VTup [x; vlist xs]])
End

Definition list_of_v_def:
  (list_of_v (VCon c [VTup [h; t]]) = h :: list_of_v t) ∧
  (list_of_v v = [])
End

Definition env_of_v_def:
  (env_of_v (VCon c [VTup [VTup [VStr n; v]; t]]) = (n, v) :: env_of_v t) ∧
  (env_of_v v = [])
End

(* a list of pairs of strings *)
Definition hints_of_v_def:
  (hints_of_v (VCon c [VTup [VTup [VStr n; VStr s]; t]]) = (n, s) :: hints_of_v t) ∧
  (hints_of_v v = [])
End

Definition has_var_def:
  (has_var [] ⇔ F) ∧
  (has_var (c::cs) ⇔ ORD c = 39 ∨ has_var cs)
End

Definition asts_of_def:
  (asts_of [] = []) ∧
  (asts_of (v::vs) = case v of VAst e => e :: asts_of vs | _ => asts_of vs)
End

Definition wrong_def:
  wrong m = VCon «Wrong» [VStr m]
End

Definition all_digits_def:
  (all_digits [] ⇔ T) ∧
  (all_digits (c::cs) ⇔ is_digit c ∧ all_digits cs)
End

(* ---- library functions ---- *)

Definition prim2i_def:
  prim2i f (a:int) (b:int) =
    if f = «add» then PVal (VInt (a + b))
    else if f = «sub» then PVal (VInt (isub a b))
    else if f = «mul» then PVal (VInt (a * b))
    else if f = «div» then (if b = 0 then PRaise (VCon «Div» []) else PVal (VInt (idiv a b)))
    else if f = «mod» then (if b = 0 then PRaise (VCon «Div» []) else PVal (VInt (imod a b)))
    else if f = «lt» then PVal (vbool (ilt a b))
    else if f = «le» then PVal (vbool (ile a b))
    else if f = «gt» then PVal (vbool (ilt b a))
    else if f = «ge» then PVal (vbool (ile b a))
    else if f = «band» then PVal (VInt (n2i (band (i2n a) (i2n b))))
    else if f = «bor» then PVal (VInt (n2i (bor (i2n a) (i2n b))))
    else if f = «bxor» then PVal (VInt (n2i (bxor (i2n a) (i2n b))))
    else if f = «shl» then PVal (VInt (n2i (shl (i2n a) (i2n b))))
    else if f = «shr» then PVal (VInt (n2i (shr (i2n a) (i2n b))))
    else PNone
End

Definition prim_apply_def:
  prim_apply f vs =
    if f = «eq» then (case vs of [a; b] => PVal (vbool (a = b)) | _ => PNone)
    else if f = «ne» then (case vs of [a; b] => PVal (vbool (a ≠ b)) | _ => PNone)
    else if f = «show» then (case vs of [a] => PVal (VStr (show_v a)) | _ => PNone)
    else if f = «dyn» then (case vs of [a] => PVal a | _ => PNone)
    else if f = «definitions» then
      PVal (vlist (MAP (λ(t, n, ls). VStr (concat [t; «.»; n])) res_defs))
    else if f = «definition» then
      (case vs of
         [VStr x] => PVal (vlist (MAP VStr (FLAT (MAP (λ(t, n, ls). if n = x then ls else []) res_defs))))
       | _ => PNone)
    else if f = «theorems» then
      PVal (vlist (MAP (λ(t, n, s, ls). VTup [VStr n; VStr s]) res_thms))
    else if f = «theorem» then
      (case vs of
         [VStr x] => PVal (vlist (MAP VStr (FLAT (MAP (λ(t, n, s, ls). if n = x then ls else []) res_thms))))
       | _ => PNone)
    else if f = «append» then
      (case vs of [a; b] => PVal (vlist (list_of_v a ++ list_of_v b)) | _ => PNone)
    else
      (case vs of
         [VInt a; VInt b] => prim2i f a b
       | [VStr a; VStr b] =>
           if f = «cat» then PVal (VStr (strcat a b))
           else if f = «str_lt» then PVal (vbool (str_lt a b))
           else PNone
       | [VStr s; VInt i] =>
           if f = «str_sub» then
             (if ile 0 i ∧ i2n i < strlen s then PVal (VInt (n2i (ORD (strsub s (i2n i)))))
              else PRaise (VCon «Subscript» []))
           else PNone
       | [VStr s; VInt i; VInt n] =>
           if f = «substr» then
             (if ile 0 i ∧ ile 0 n ∧ i2n i + i2n n ≤ strlen s then
                PVal (VStr (implode (TAKE (i2n n) (DROP (i2n i) (explode s)))))
              else PRaise (VCon «Subscript» []))
           else PNone
       | [VInt i] =>
           if f = «int_to_str» then PVal (VStr (int_to_str i))
           else if f = «chr» then PVal (VStr (implode [CHR (i2n i MOD 256)]))
           else PNone
       | [VStr s] =>
           if f = «str_len» then PVal (VInt (n2i (strlen s)))
           else if f = «str_to_int» then
             (if 0 < strlen s ∧ all_digits (explode s) then
                PVal (VCon «Some» [VInt (n2i (digs_num 0 (explode s)))])
              else PVal (VCon «None» []))
           else if f = «parse» then
             (let (ds, err) = parse_items s in
                if err = «» then PVal (VCon «Ok» [vlist (MAP VAst ds)])
                else PVal (VCon «Err» [VStr err]))
           else if f = «parse_exp» then
             (let (e, err) = parse_exp s in
                if err = «» then PVal (VCon «Ok» [VAst e]) else PVal (VCon «Err» [VStr err]))
           else PNone
       | [VCon c []] => if f = «not» then PVal (vbool (c = «False»)) else PNone
       | [VAst e] => if f = «print_ast» then PVal (VStr (pp_item e)) else PNone
       | _ => PNone)
End

(* ---- patterns ---- *)

Definition pmatch_def:
  (pmatch PWild v env = SOME env) ∧
  (pmatch (PVar x) v env = SOME ((x, v) :: env)) ∧
  (pmatch (PLit l) v env =
     case l of
       LInt i => if v = VInt i then SOME env else NONE
     | LStr s => if v = VStr s then SOME env else NONE) ∧
  (pmatch (PCon c ps) v env =
     case v of
       VCon c2 vs => if c = c2 then pmatch_l ps vs env else NONE
     | _ => NONE) ∧
  (pmatch (PTup ps) v env =
     case v of
       VTup vs => pmatch_l ps vs env
     | _ => NONE) ∧
  (pmatch_l [] vs env = (case vs of [] => SOME env | _ => NONE)) ∧
  (pmatch_l (p::ps) vs env =
     case vs of
       [] => NONE
     | (v::vr) =>
         (case pmatch p v env of
            NONE => NONE
          | SOME env1 => pmatch_l ps vr env1))
End

Definition first_arm_def:
  (first_arm [] v env = NONE) ∧
  (first_arm ((p, e)::arms) v env =
     case pmatch p v env of
       SOME env1 => SOME (env1, e)
     | NONE => first_arm arms v env)
End

(* ---- quotation: the values of the antiquotations replace them, in order ---- *)

Definition lift_def:
  lift v =
    case v of
      VAst e => e
    | VInt i => ELit (LInt i)
    | VStr s => ELit (LStr s)
    | _ => ENode NTup []
End

Definition splice_def:
  (splice (ELit l) vs = (ELit l, vs)) ∧
  (splice (EVar x) vs = (EVar x, vs)) ∧
  (splice (ENode tag es) vs = (let (es1, vs1) = splice_l es vs in (ENode tag es1, vs1))) ∧
  (splice (EFn p b) vs = (let (b1, vs1) = splice b vs in (EFn p b1, vs1))) ∧
  (splice (ELet p a b) vs =
     let (a1, vs1) = splice a vs in
     let (b1, vs2) = splice b vs1 in (ELet p a1 b1, vs2)) ∧
  (splice (ECase s arms) vs =
     let (s1, vs1) = splice s vs in
     let (arms1, vs2) = splice_a arms vs1 in (ECase s1 arms1, vs2)) ∧
  (splice (EHandle a arms) vs =
     let (a1, vs1) = splice a vs in
     let (arms1, vs2) = splice_a arms vs1 in (EHandle a1 arms1, vs2)) ∧
  (splice (EHole h t) vs = (EHole h t, vs)) ∧
  (splice (EQuote q) vs = (EQuote q, vs)) ∧
  (splice (EAnti a) vs = (case vs of [] => (EAnti a, []) | (v::r) => (lift v, r))) ∧
  (splice_l [] vs = ([], vs)) ∧
  (splice_l (e::es) vs =
     let (e1, vs1) = splice e vs in
     let (es1, vs2) = splice_l es vs1 in (e1::es1, vs2)) ∧
  (splice_a [] vs = ([], vs)) ∧
  (splice_a ((p, e)::arms) vs =
     let (e1, vs1) = splice e vs in
     let (arms1, vs2) = splice_a arms vs1 in ((p, e1)::arms1, vs2))
End

(* a hole filled: every ?h in the term becomes the given term *)
Definition fill_def:
  (fill h x (ELit l) = ELit l) ∧
  (fill h x (EVar y) = EVar y) ∧
  (fill h x (ENode tag es) = ENode tag (fill_l h x es)) ∧
  (fill h x (EFn p b) = EFn p (fill h x b)) ∧
  (fill h x (ELet p a b) = ELet p (fill h x a) (fill h x b)) ∧
  (fill h x (ECase s arms) = ECase (fill h x s) (fill_a h x arms)) ∧
  (fill h x (EHandle a arms) = EHandle (fill h x a) (fill_a h x arms)) ∧
  (fill h x (EHole g t) = if g = h then x else EHole g t) ∧
  (fill h x (EQuote q) = EQuote q) ∧
  (fill h x (EAnti a) = EAnti a) ∧
  (fill_l h x [] = []) ∧
  (fill_l h x (e::es) = fill h x e :: fill_l h x es) ∧
  (fill_a h x [] = []) ∧
  (fill_a h x ((p, e)::arms) = (p, fill h x e) :: fill_a h x arms)
End

(* the arms given for the ask labelled l are added to the case that scrutinises it *)
Definition is_ask_def:
  is_ask (l:num) e ⇔
    case e of
      ENode (NAsk l1 m) es => l1 = l
    | ENode (NAskV l1) es => l1 = l
    | _ => F
End

Definition patch_def:
  (patch l arms (ELit x) = ELit x) ∧
  (patch l arms (EVar y) = EVar y) ∧
  (patch l arms (ENode tag es) = ENode tag (patch_l l arms es)) ∧
  (patch l arms (EFn p b) = EFn p (patch l arms b)) ∧
  (patch l arms (ELet p a b) = ELet p (patch l arms a) (patch l arms b)) ∧
  (patch l arms (ECase s cs) =
     ECase (patch l arms s) (if is_ask l s then patch_a l arms cs ++ arms else patch_a l arms cs)) ∧
  (patch l arms (EHandle a cs) = EHandle (patch l arms a) (patch_a l arms cs)) ∧
  (patch l arms (EHole g t) = EHole g t) ∧
  (patch l arms (EQuote q) = EQuote q) ∧
  (patch l arms (EAnti a) = EAnti a) ∧
  (patch_l l arms [] = []) ∧
  (patch_l l arms (e::es) = patch l arms e :: patch_l l arms es) ∧
  (patch_a l arms [] = []) ∧
  (patch_a l arms ((p, e)::cs) = (p, patch l arms e) :: patch_a l arms cs)
End

(* ---- names ---- *)

Definition find_fun_def:
  (find_fun f [] = NONE) ∧
  (find_fun f (d::ds) =
     case d of
       ENode (NMFun g ps) [b] => if g = f then SOME (ps, b) else find_fun f ds
     | _ => find_fun f ds)
End

Definition mems_of_def:
  mems_of img (n:num) = case ALOOKUP img.iobjs n of SOME o => o.omems | NONE => []
End

(* a function by name: the object's own, then the program's *)
Definition the_fun_def:
  the_fun img n f =
    case find_fun f (mems_of img n) of
      SOME x => SOME x
    | NONE => find_fun f img.idecls
End

Definition lookup_var_def:
  lookup_var img st env x =
    case ALOOKUP env x of
      SOME v => SOME v
    | NONE =>
        (case ALOOKUP st.sflds x of
           SOME v => SOME v
         | NONE =>
             (case the_fun img st.sobj x of
                SOME y => SOME (VFn x [])
              | NONE => NONE))
End

(* ---- results of a step ---- *)

Definition ret_def:
  ret img st v = (img, (st with sctl := CVal v), SRun)
End

Definition rz_def:
  rz img st v = (img, (st with sctl := CRaise v), SRun)
End

Definition apply_fn_def:
  apply_fn img st f x =
    case f of
      VClo env p b =>
        (case pmatch p x env of
           SOME env1 => (img, (st with sctl := CExp env1 b), SRun)
         | NONE => rz img st (VCon «Bind» []))
    | VFn nm args =>
        (case the_fun img st.sobj nm of
           NONE => rz img st (wrong (strcat «no function » nm))
         | SOME (ps, b) =>
             if LENGTH args + 1 < LENGTH ps then ret img st (VFn nm (args ++ [x]))
             else
               (case pmatch_l ps (args ++ [x]) [] of
                  SOME env1 => (img, (st with sctl := CExp env1 b), SRun)
                | NONE => rz img st (VCon «Bind» [])))
    | _ => rz img st (wrong «applied something that is not a function»)
End

(* ---- objects and facets ---- *)

Definition init_seq_def:
  (init_seq [] = ENode NTup []) ∧
  (init_seq (m::ms) =
     case m of
       ENode (NMState x t) [e] => ENode NSeq [ENode (NAssign x) [e]; init_seq ms]
     | _ => init_seq ms)
End

Definition has_state_def:
  (has_state [] ⇔ F) ∧
  (has_state (m::ms) ⇔ (case m of ENode (NMState x t) es => T | _ => has_state ms))
End

Definition facet0_def:
  facet0 (n:num) kd ifc =
    <| fobj := n; fkd := kd; fall := T; fallow := []; ftag := (0:int); fepoch := 0;
       flive := T; fparent := NONE; fonce := F; fiface := ifc; fgone := F |>
End

Definition first_iface_def:
  first_iface is = join_ifaces is
End

(* new K(args): object n, its full facet n+1, its meta facet n+2 *)
Definition new_obj_def:
  new_obj img cls args =
    case find_class cls img.idecls of
      NONE => NONE
    | SOME (ps, is, ms) =>
        if LENGTH ps ≠ LENGTH args then NONE
        else
          (let n = img.inext in
           let ifc = first_iface is in
           let o = <| ocls := cls; omems := ms; oflds := zip (MAP FST ps) args;
                      obox := (if has_state ms then [BRun (init_seq ms)] else []);
                      obusy := F; olive := T; oface := n + 1 |> in
             SOME ((img with <| inext := n + 3;
                                iobjs := img.iobjs ++ [(n, o)];
                                ifacets := img.ifacets ++
                                           [(n + 1, facet0 n KObj ifc); (n + 2, facet0 n KMeta «Meta»)] |>),
                   VRec [(«it», VRef img.ivat (n + 1) 0 ifc);
                         («meta», VRef img.ivat (n + 2) 0 «Meta»)]))
End

Definition keep_allowed_def:
  keep_allowed fc names = if fc.fall then names else FILTER (λn. MEM n fc.fallow) names
End

(* restrict: a child facet allowing `names`, tagged g, and its revoker *)
Definition k_restrict_def:
  k_restrict img (f:num) j names (g:int) =
    case ALOOKUP img.ifacets f of
      NONE => (img, NONE)
    | SOME fc =>
        if ¬fc.flive then (img, NONE)
        else
          (let n = img.inext in
           let child = (fc with <| fall := F; fallow := keep_allowed fc names; ftag := g;
                                   fparent := SOME f; fiface := j |>) in
           let rev = facet0 fc.fobj (KRev n) «Revoker» in
             ((img with <| inext := n + 2; ifacets := img.ifacets ++ [(n, child); (n + 1, rev)] |>),
              SOME (VRec [(«it», VRef img.ivat n fc.fepoch j);
                          («revoke», VRef img.ivat (n + 1) 0 «Revoker»)])))
End

(* ---- nodes ---- *)

Definition apply_node_def:
  apply_node img st tag vs =
    case tag of
      NCon c => ret img st (VCon c vs)
    | NTup => ret img st (VTup vs)
    | NRec ls => ret img st (VRec (zip ls vs))
    | NProj l =>
        (case vs of
           [VRec fs] =>
             (case ALOOKUP fs l of
                SOME v => ret img st v
              | NONE => rz img st (wrong (strcat «no field » l)))
         | _ => rz img st (wrong (strcat «projection from something not a record: » l)))
    | NApp => (case vs of [f; x] => apply_fn img st f x | _ => rz img st (wrong «application»))
    | NSeq => (case vs of [a; b] => ret img st b | _ => rz img st (wrong «sequence»))
    | NRaise => (case vs of [v] => rz img st v | _ => rz img st (wrong «raise»))
    | NAssign x =>
        (case vs of
           [v] => (img, (st with <| sctl := CVal vunit; sflds := aupd x v st.sflds |>), SRun)
         | _ => rz img st (wrong «assignment»))
    | NPrim f =>
        (case prim_apply f vs of
           PVal v => ret img st v
         | PRaise v => rz img st v
         | PNone =>
             (case ext_prim f vs of
                SOME v => ret img st v
              | NONE => rz img st (wrong (strcat «prim » f))))
    | NAsk lbl m =>
        (case vs of
           [t; a] => (img, (st with slbl := lbl), SAsk t m a)
         | _ => rz img st (wrong «ask»))
    | NAskV lbl =>
        (case vs of
           [t; VSel i m; a] => (img, (st with slbl := lbl), SAsk t m a)
         | _ => rz img st (wrong «ask»))
    | NTell m =>
        (case vs of
           [t; a] => (img, (st with <| sctl := CVal vunit; souts := Msg t m a NONE :: st.souts |>), SRun)
         | _ => rz img st (wrong «tell»))
    | NTellV =>
        (case vs of
           [t; VSel i m; a] =>
             (img, (st with <| sctl := CVal vunit; souts := Msg t m a NONE :: st.souts |>), SRun)
         | _ => rz img st (wrong «tell»))
    | NNew c =>
        (case new_obj img c vs of
           SOME (img1, v) => ret img1 st v
         | NONE => rz img st (wrong (strcat «new » c)))
    | NSpawn =>
        (case vs of
           (VCode cls ds :: args) =>
             (let child = img.ivat ++ [img.inext] in
              let ifc = (case find_class cls ds of SOME (ps, is, ms) => first_iface is | NONE => «Any») in
              let m = Msg (VRef child 0 0 «Ctl») «install» (VTup [VCode cls ds; VTup args]) NONE in
                ((img with inext := img.inext + 1),
                 (st with <| sctl := CVal (VRec [(«ctl», VRef child 0 0 «Ctl»);
                                                 («it», VRef child 2 0 ifc);
                                                 («meta», VRef child 3 0 «Meta»)]);
                             souts := m :: st.souts |>),
                 SRun))
         | _ => rz img st (wrong «spawn»))
    | NRestrict j =>
        (case vs of
           [VRef vat f ep i; VInt g] =>
             if vat = img.ivat then
               (case k_restrict img f j (iface_names img.idecls j) g of
                  (img1, SOME v) => ret img1 st v
                | (img1, NONE) => rz img1 st (VCon «Refused» [VCon «Dead» []]))
             else
               (img, (st with slbl := 0),
                SAsk (VRef vat f ep i) «restrict»
                     (VTup [VStr j; vlist (MAP VStr (iface_names img.idecls j)); VInt g]))
         | _ => rz img st (wrong «restrict»))
    | NCheck c =>
        (case vs of
           [v] =>
             (let ds = asts_of (list_of_v v) in
              let errs = (case find_class c ds of
                            NONE => [strcat «the code declares no object » c]
                          | SOME x => check_prog (kernel_decls ++ ds)) in
                if NULL errs then ret img st (VCon «Ok» [VCode c ds])
                else ret img st (VCon «Err» [vlist (MAP VStr errs)]))
         | _ => rz img st (wrong «check»))
    | NEval =>
        (case vs of
           [VAst e; envv; hv] =>
             (let env = env_of_v envv in
              let (errs, t) = check_eval img.idecls (prog_funs img.idecls) env (hints_of_v hv) e in
              let ts = pp_ty 0 t in
              let tv = VStr (if has_var (explode ts) then «» else ts) in
                (* the value, then its type as text: the frame pairs them when the value comes *)
                if NULL errs then
                  (img, (st with <| sctl := CExp env e;
                                    sstk := FList (KNode NTup) [] [] [ELit (LStr (case tv of VStr x => x | _ => «»))]
                                            :: st.sstk |>), SRun)
                else rz img st (VCon «Fail» [VStr (str_join «; » errs)]))
         | _ => rz img st (wrong «eval»))
    | NCast t =>
        (case vs of
           [v] => if vcheck img.idecls t v then ret img st v
                  else rz img st (VCon «Fail» [VStr (strcat «not a » (pp_ty 0 t))])
         | _ => rz img st (wrong «cast»))
    | NSelf =>
        (case ALOOKUP img.iobjs st.sobj of
           SOME o =>
             (case ALOOKUP img.ifacets o.oface of
                SOME fc => ret img st (VRef img.ivat o.oface fc.fepoch fc.fiface)
              | NONE => rz img st (wrong «self»))
         | NONE => rz img st (wrong «self»))
    | NDefer =>
        (case st.sslot of
           SOME s => (img, (st with <| sctl := CVal s; sslot := NONE |>), SRun)
         | NONE => rz img st (VCon «Fail» [VStr «no reply is owed»]))
    | NSel i m => ret img st (VSel i m)
    | _ => rz img st (wrong «a declaration was evaluated»)
End

(* ---- one transition ---- *)

Definition step_def:
  step img st =
    case st.sctl of
      CExp env e =>
        (case e of
           ELit l => ret img st (case l of LInt i => VInt i | LStr s => VStr s)
         | EVar x =>
             (case lookup_var img st env x of
                SOME v => ret img st v
              | NONE => rz img st (wrong (strcat «unbound » x)))
         | ENode tag es =>
             (case es of
                [] => apply_node img st tag []
              | (e1::r) =>
                  (img, (st with <| sctl := CExp env e1;
                                    sstk := FList (KNode tag) [] env r :: st.sstk |>), SRun))
         | EFn p b => ret img st (VClo env p b)
         | ELet p a b =>
             (img, (st with <| sctl := CExp env a; sstk := FLet env p b :: st.sstk |>), SRun)
         | ECase s arms =>
             (img, (st with <| sctl := CExp env s; sstk := FCase env arms :: st.sstk |>), SRun)
         | EHandle a arms =>
             (img, (st with <| sctl := CExp env a; sstk := FHandle env arms :: st.sstk |>), SRun)
         | EHole h t => (img, st, SHole h)
         | EQuote q =>
             (case antis q of
                [] => ret img st (VAst q)
              | (a1::r) =>
                  (img, (st with <| sctl := CExp env a1;
                                    sstk := FList (KQuote q) [] env r :: st.sstk |>), SRun))
         | EAnti a => rz img st (wrong «~ outside a quotation»))
    | CVal v =>
        (case st.sstk of
           [] => (img, st, SDone v)
         | (f::stk) =>
             (case f of
                FList kd vs env es =>
                  (case es of
                     [] =>
                       (case kd of
                          KNode tag => apply_node img (st with sstk := stk) tag (REVERSE (v::vs))
                        | KQuote q =>
                            ret img (st with sstk := stk) (VAst (FST (splice q (REVERSE (v::vs))))))
                   | (e1::r) =>
                       (img, (st with <| sctl := CExp env e1;
                                         sstk := FList kd (v::vs) env r :: stk |>), SRun))
              | FLet env p b =>
                  (case pmatch p v env of
                     SOME env1 => (img, (st with <| sctl := CExp env1 b; sstk := stk |>), SRun)
                   | NONE => rz img (st with sstk := stk) (VCon «Bind» []))
              | FCase env arms =>
                  (case first_arm arms v env of
                     SOME (env1, b) => (img, (st with <| sctl := CExp env1 b; sstk := stk |>), SRun)
                   | NONE =>
                       if open_con img.idecls v then (img, st, SNoArm v)
                       else rz img (st with sstk := stk) (VCon «Match» []))
              | FHandle env arms => (img, (st with sstk := stk), SRun)))
    | CRaise v =>
        (case st.sstk of
           [] => (img, st, SFail v)
         | (f::stk) =>
             (case f of
                FHandle env arms =>
                  (case first_arm arms v env of
                     SOME (env1, b) => (img, (st with <| sctl := CExp env1 b; sstk := stk |>), SRun)
                   | NONE => (img, (st with sstk := stk), SRun))
              | _ => (img, (st with sstk := stk), SRun)))
End
