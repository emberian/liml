Theory scopedReplyFamily
Ancestors scopedOperationProgram residentSource residentExpr residentChecker
          residentCalculus arithmetic list option pair

(* Arguments and replies have their wire carrier encoded as one natural.
   Case code is a separately typed language over an admitted outer return
   and the ordered journal reached by this particular invocation. *)
Datatype:
  sf_expr = SFLit num | SFBool bool | SFArg | SFResult | SFReceipt num
          | SFJournal num num | SFAdd sf_expr sf_expr | SFEq sf_expr sf_expr
          | SFIf sf_expr sf_expr sf_expr
End
Datatype:
  sf_case = SFCase num sf_expr sf_expr sf_expr sf_expr
End
Datatype:
  sf_edition = SFEdition so_type num (sf_case list)
End

Definition sf_type_def:
  sf_type (SFLit n) = SOME SONat /\
  sf_type (SFBool b) = SOME SOBool /\
  sf_type SFArg = SOME SONat /\ sf_type SFResult = SOME SONat /\
  sf_type (SFReceipt col) = (if col < 8 then SOME SONat else NONE) /\
  sf_type (SFJournal i col) = (if col < 8 then SOME SONat else NONE) /\
  sf_type (SFAdd a b) =
    (if sf_type a = SOME SONat /\ sf_type b = SOME SONat then SOME SONat else NONE) /\
  sf_type (SFEq a b) =
    (if IS_SOME (sf_type a) /\ sf_type a = sf_type b then SOME SOBool else NONE) /\
  sf_type (SFIf t a b) =
    (if sf_type t = SOME SOBool /\ sf_type a = sf_type b then sf_type a else NONE)
End

Definition sf_lower_def:
  sf_lower (SFLit n) = Number n /\
  sf_lower (SFBool b) = Number (if b then 1 else 0) /\
  sf_lower SFArg = Field 0 6 /\ sf_lower SFResult = Field 0 7 /\
  sf_lower (SFReceipt col) = Field 0 col /\ sf_lower (SFJournal i col) = Field (SUC i) col /\
  sf_lower (SFAdd a b) = AddExpr (sf_lower a) (sf_lower b) /\
  sf_lower (SFEq a b) = EqualExpr (sf_lower a) (sf_lower b) /\
  sf_lower (SFIf t a b) = SelectExpr (sf_lower t) (sf_lower a) (sf_lower b)
End

Definition sf_eval_def:
  sf_eval env e = interpret env (sf_lower e)
End

Definition sf_id_def:
  sf_id (SFCase id guard root question witness) = id
End
Definition sf_case_wf_def:
  sf_case_wf (SFCase id g r q w) <=>
    sf_type g = SOME SOBool /\ sf_type r = SOME SONat /\
    sf_type q = SOME SONat /\ sf_type w = SOME SONat
End
Definition sf_wf_def:
  sf_wf (SFEdition A version cases) <=>
    EVERY sf_case_wf cases /\ ALL_DISTINCT (MAP sf_id cases)
End
Definition sf_extends_def:
  sf_extends (SFEdition A v cs) (SFEdition B u ds) <=>
    A = B /\ v < u /\ (?extra. ds = cs ++ extra) /\ sf_wf (SFEdition B u ds)
End

Definition sf_one_def:
  sf_one (eval:sf_expr -> num option) (SFCase id g r q w) =
    OPTION_BIND (eval g) (\b. if b = 0 then SOME [] else
    OPTION_BIND (eval r) (\root. OPTION_BIND (eval q) (\question.
    OPTION_MAP (\witness. [(id,root,question,witness)]) (eval w))))
End
Definition sf_require_with_def:
  sf_require_with eval [] = SOME [] /\
  sf_require_with eval (c::cs) =
    OPTION_BIND (sf_one eval c)
       (\slots. OPTION_MAP (APPEND slots) (sf_require_with eval cs))
End
Definition sf_require_def:
  sf_require env cases = sf_require_with (sf_eval env) cases
End

Definition sf_holes_def:
  sf_holes (fs:(num#num#num)list) (slots:(num#num#num#num)list) =
    REVERSE (nub (REVERSE (FILTER (\t. ~MEM t fs) (MAP SND slots))))
End

Datatype:
  sf_verdict = SFUnavailable | SFWait ((num#num#num#num) list) ((num#num#num) list)
                             | SFPaid ((num#num#num#num) list)
End

Definition sf_gate_def:
  sf_gate fs (SFEdition carrier version cases) request row journal =
    if ~sf_wf (SFEdition carrier version cases) \/ LENGTH request <> 7 \/
       row <> request ++ [LAST row] \/ ~so_value carrier (LAST row) \/
       ~EVERY (\r. LENGTH r = 8) journal then SFUnavailable
    else case sf_require (row::journal) cases of NONE => SFUnavailable
       | SOME slots => let missing = sf_holes fs slots in
                       if missing = [] then SFPaid slots else SFWait slots missing
End

Theorem sf_require_with_append:
  !a b. sf_require_with eval (a ++ b) =
    OPTION_BIND (sf_require_with eval a) (\xs. OPTION_MAP (APPEND xs) (sf_require_with eval b))
Proof
  Induct >> simp[sf_require_with_def] >> rpt gen_tac >>
  Cases_on `sf_one eval h` >> Cases_on `sf_require_with eval a` >>
  Cases_on `sf_require_with eval b` >> simp[]
QED

Theorem sf_require_append:
  sf_require env (a ++ b) =
    OPTION_BIND (sf_require env a) (\xs. OPTION_MAP (APPEND xs) (sf_require env b))
Proof simp[sf_require_def,sf_require_with_append]
QED

Theorem sf_holes_mem:
  MEM t (sf_holes fs slots) <=> MEM t (MAP SND slots) /\ ~MEM t fs
Proof simp[sf_holes_def,MEM_nub,MEM_FILTER] >> metis_tac[]
QED

Theorem sf_holes_distinct:
  ALL_DISTINCT (sf_holes fs slots)
Proof simp[sf_holes_def,ALL_DISTINCT_REVERSE]
QED

Theorem sf_holes_empty:
  sf_holes fs slots = [] <=> !t. MEM t (MAP SND slots) ==> MEM t fs
Proof simp[sf_holes_def,FILTER_EQ_NIL,EVERY_MEM]
QED

Theorem sf_gate_paid_iff:
  sf_gate fs (SFEdition A v cs) q row j = SFPaid slots <=>
  sf_wf (SFEdition A v cs) /\ LENGTH q = 7 /\ row = q ++ [LAST row] /\
  so_value A (LAST row) /\ EVERY (\r. LENGTH r = 8) j /\
  sf_require (row::j) cs = SOME slots /\
  (!t. MEM t (MAP SND slots) ==> MEM t fs)
Proof
  rw[sf_gate_def] >> BasicProvers.every_case_tac >>
  gvs[sf_holes_empty,EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF] >> metis_tac[]
QED
