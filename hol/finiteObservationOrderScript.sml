Theory finiteObservationOrder
Ancestors
  list pred_set

(* HOL's nub keeps the last occurrence. Reversing its input and output
   keeps the first observation of each value. *)
Definition foo_first_def:
  foo_first xs = REVERSE (nub (REVERSE xs))
End

Theorem foo_first_nil[simp]:
  foo_first [] = []
Proof simp[foo_first_def]
QED

Theorem foo_first_set[simp]:
  set (foo_first xs) = set xs
Proof simp[foo_first_def]
QED

Theorem foo_first_mem:
  MEM x (foo_first xs) <=> MEM x xs
Proof simp[]
QED

Theorem foo_first_distinct[simp]:
  ALL_DISTINCT (foo_first xs)
Proof simp[foo_first_def]
QED

Theorem foo_nub_filter[local]:
  nub (FILTER P xs) = FILTER P (nub xs)
Proof
  Induct_on `xs` >> simp[nub_def] >> rw[] >> gvs[nub_def,MEM_FILTER]
QED

Theorem foo_first_filter:
  foo_first (FILTER P xs) = FILTER P (foo_first xs)
Proof simp[foo_first_def,FILTER_REVERSE,GSYM foo_nub_filter]
QED

Theorem foo_first_append:
  foo_first (xs ++ ys) =
    foo_first xs ++ FILTER (\x. ~MEM x xs) (foo_first ys)
Proof
  simp[foo_first_def,REVERSE_APPEND,nub_append,foo_nub_filter,
       FILTER_REVERSE]
QED

Theorem foo_first_cons:
  foo_first (x::xs) = x :: FILTER (\y. y <> x) (foo_first xs)
Proof
  mp_tac (Q.INST [`xs` |-> `[x]`, `ys` |-> `xs`] foo_first_append) >>
  simp[foo_first_def,nub_def]
QED

Theorem foo_first_length:
  LENGTH (foo_first xs) = CARD (set xs)
Proof metis_tac[foo_first_set,foo_first_distinct,ALL_DISTINCT_CARD_LIST_TO_SET]
QED

Theorem foo_first_minimum:
  set xs SUBSET set cover ==> LENGTH (foo_first xs) <= LENGTH cover
Proof
  strip_tac >> simp[foo_first_length] >>
  metis_tac[CARD_SUBSET,FINITE_LIST_TO_SET,CARD_LIST_TO_SET,
            arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem foo_first_minimum_eq:
  set xs SUBSET set cover ==>
  (LENGTH (foo_first xs) = LENGTH cover <=>
   set cover = set xs /\ ALL_DISTINCT cover)
Proof
  strip_tac >> simp[foo_first_length] >> eq_tac >> strip_tac
  >- (`CARD (set xs) <= CARD (set cover)`
        by metis_tac[CARD_SUBSET,FINITE_LIST_TO_SET] >>
      `CARD (set cover) <= LENGTH cover` by metis_tac[CARD_LIST_TO_SET] >>
      `CARD (set cover) = LENGTH cover` by decide_tac >>
      metis_tac[SUBSET_EQ_CARD,FINITE_LIST_TO_SET,CARD_LIST_TO_SET_ALL_DISTINCT])
  >- metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET]
QED
