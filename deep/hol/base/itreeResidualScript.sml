(*
  Residuals of interaction trees: the subtree reached by a list of answers,
  the questions asked on the way, and grafting a tree at a path.
  Pure itree facts; nothing here mentions CakeML.
*)
Theory itreeResidual
Ancestors
  itree words
Libs
  preamble

(* ---------- residuals of interaction trees ---------- *)

(* the subtree reached by a list of answers *)
Definition follow_def:
  follow t [] = SOME t ∧
  follow (Vis e k) (a::as) = follow (k a) as ∧
  follow (Ret r) (a::as) = NONE ∧
  follow Div (a::as) = NONE
End

(* the questions asked on the way *)
Definition asked_def:
  asked t [] = [] ∧
  asked (Vis e k) (a::as) = e :: asked (k a) as ∧
  asked (Ret r) (a::as) = [] ∧
  asked Div (a::as) = []
End

(* every answer on the path is a reply of the length its call asked for
   (CakeML's FFI convention; any other answer ends the program) *)
Definition fits_def:
  fits t [] = T ∧
  fits (Vis e k) (a::as) =
    (case a of
     | INL _ => F
     | INR (y:word8 list) => LENGTH y = LENGTH (SND (SND e)) ∧ fits (k a) as) ∧
  fits (Ret r) (a::as) = F ∧
  fits Div (a::as) = F
End

(* replace the subtree at a path *)
Definition splice_def:
  splice t [] u = u ∧
  splice (Vis e k) (a::as) u =
    Vis e (λx. if x = a then splice (k a) as u else k x) ∧
  splice (Ret r) (a::as) u = Ret r ∧
  splice Div (a::as) u = Div
End

Theorem fits_follow:
  ∀as t. fits t as ⇒ ∃t'. follow t as = SOME t'
Proof
  Induct >> rw[follow_def] >>
  Cases_on `t` >> gvs[fits_def, follow_def] >>
  Cases_on `h` >> gvs[]
QED

Theorem follow_APPEND:
  ∀as bs t. follow t (as ++ bs) =
    case follow t as of NONE => NONE | SOME t' => follow t' bs
Proof
  Induct >> rw[follow_def] >>
  Cases_on `t` >> gvs[follow_def]
QED

