Theory coordinateReadoutWords
Ancestors dependentCoordinateReadout list option pair

(* NONE is an observed undefined projection. Its singleton tag makes it
   distinguishable from both a projected zero and an empty inverse image. *)
Definition dck_option_words_def:
  dck_option_words NONE = [0n] /\
  dck_option_words (SOME n) = [1;n]
End

Definition dck_result_words_def:
  dck_result_words DCKEmpty = [12n] /\
  dck_result_words (DCKCommon v) = 14::dck_option_words v /\
  dck_result_words (DCKClash x v y w) =
    15::x::(dck_option_words v ++ y::dck_option_words w)
End

Definition dck_take_option_def:
  dck_take_option [] = NONE /\
  dck_take_option (tag::ws) =
    if tag = 0n then SOME (NONE,ws) else
    if tag = 1 then (case ws of [] => NONE | n::rest => SOME (SOME n,rest))
    else NONE
End

Theorem dck_take_option_exact:
  dck_take_option ws = SOME (v,rest) <=> ws = dck_option_words v ++ rest
Proof
  Cases_on `v` >> Cases_on `ws` >> simp[dck_option_words_def,dck_take_option_def] >>
  rw[] >> gvs[] >> Cases_on `t` >> gvs[]
QED

Definition dck_unpack_result_def:
  dck_unpack_result [] = NONE /\
  dck_unpack_result (tag::ws) =
    if tag = 12n then (if NULL ws then SOME DCKEmpty else NONE) else
    if tag = 14 then
      (case dck_take_option ws of SOME (v,[]) => SOME (DCKCommon v) | _ => NONE)
    else if tag = 15 then
      (case ws of [] => NONE | x::more =>
       case dck_take_option more of SOME (v,y::tail) =>
         (case dck_take_option tail of SOME (w,[]) => SOME (DCKClash x v y w) | _ => NONE)
       | _ => NONE)
    else NONE
End

Theorem dck_unpack_result_exact:
  dck_unpack_result ws = SOME verdict <=> ws = dck_result_words verdict
Proof
  Cases_on `verdict` >> Cases_on `ws` >>
  simp[dck_unpack_result_def,dck_result_words_def,AllCaseEqs(),dck_take_option_exact,NULL_EQ] >>
  eq_tac >> strip_tac >> gvs[]
QED

Theorem dck_unpack_result_words[simp]:
  dck_unpack_result (dck_result_words verdict) = SOME verdict
Proof simp[dck_unpack_result_exact]
QED

Theorem dck_result_words_injective[simp]:
  dck_result_words left = dck_result_words right <=> left = right
Proof metis_tac[dck_unpack_result_words,optionTheory.SOME_11]
QED
