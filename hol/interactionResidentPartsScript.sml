Theory interactionResidentParts
Ancestors list pair option arithmetic

(* A component consumes its canonical prefix and returns the intact suffix.
   The count controls recursion even when a component consumes zero words. *)
Definition ird_exact_def:
  ird_exact get put <=>
    !xs v rest. get xs = SOME (v,rest) <=> xs = put v ++ rest
End

Definition ird_word_def:
  ird_word ([]:num list) = NONE /\
  ird_word (x::xs) = SOME (x,xs)
End

Definition iwr_word_def:
  iwr_word (x:num) = [x]
End

Theorem ird_word_exact:
  ird_exact ird_word iwr_word
Proof simp[ird_exact_def,iwr_word_def] >> Cases >> simp[ird_word_def]
QED

Definition ird_pair_def:
  ird_pair getL getR xs =
    case getL xs of NONE => NONE | SOME (v,ys) =>
      case getR ys of NONE => NONE | SOME (w,rest) => SOME ((v,w),rest)
End

Definition iwr_pair_def:
  iwr_pair putL putR (v,w) = putL v ++ putR w
End

Theorem ird_pair_exact:
  ird_exact getL putL /\ ird_exact getR putR ==>
  ird_exact (ird_pair getL getR) (iwr_pair putL putR)
Proof
  simp[ird_exact_def,FORALL_PROD,ird_pair_def,iwr_pair_def] >>
  rpt strip_tac >> simp[AllCaseEqs(),EXISTS_PROD] >> metis_tac[APPEND_ASSOC]
QED

Definition ird_many_def:
  ird_many get 0 xs = SOME ([],xs) /\
  ird_many get (SUC n) xs =
    case get xs of NONE => NONE | SOME (v,ys) =>
      case ird_many get n ys of NONE => NONE | SOME (vs,rest) => SOME (v::vs,rest)
End

Definition ird_list_def:
  ird_list get ([]:num list) = NONE /\
  ird_list get (n::xs) = ird_many get n xs
End

Definition iwr_list_def:
  iwr_list put vs = LENGTH vs :: FLAT (MAP put vs)
End

Theorem ird_many_exact:
  ird_exact get put ==>
  !n xs vs rest. ird_many get n xs = SOME (vs,rest) <=>
    LENGTH vs = n /\ xs = FLAT (MAP put vs) ++ rest
Proof
  strip_tac >> Induct >- (rpt gen_tac >> Cases_on `vs` >> simp[ird_many_def]) >>
  rpt gen_tac >> Cases_on `vs` >>
  simp[ird_many_def,AllCaseEqs(),EXISTS_PROD] >> fs[ird_exact_def] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem ird_list_exact:
  ird_exact get put ==> ird_exact (ird_list get) (iwr_list put)
Proof
  disch_then (assume_tac o MATCH_MP ird_many_exact) >>
  simp[ird_exact_def] >> Cases >> simp[ird_list_def,iwr_list_def] >> metis_tac[]
QED
