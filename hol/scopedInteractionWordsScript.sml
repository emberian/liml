Theory scopedInteractionWords
Ancestors scopedInteractionGate rich_list list pair option arithmetic

(* The host retains a whole scoped offer in each edit. Its inner decoder
   interprets the offer. Here the splice length and the command suffix are
   checked at the boundary, keeping all of the offered words observable. *)
Definition siw_choice_def:
  siw_choice (SIGRequest id) = [0n;id] /\
  siw_choice (SIGAdopt name) = [1;name] /\
  siw_choice SIGResume = [2]
End

Definition siw_read_choice_def:
  siw_read_choice [] = NONE /\
  siw_read_choice [t] = (if t = 2n then SOME SIGResume else NONE) /\
  siw_read_choice [t;i] = (if t = 0 then SOME (SIGRequest i)
                            else if t = 1 then SOME (SIGAdopt i) else NONE) /\
  siw_read_choice (t::i::j::rest) = NONE
End

Theorem siw_read_choice_exact:
  siw_read_choice xs = SOME act <=> xs = siw_choice act
Proof
  Cases_on `xs` >> simp[siw_read_choice_def] >> TRY (Cases_on `act` >> simp[siw_choice_def]) >>
  Cases_on `t` >> simp[siw_read_choice_def] >>
  TRY (Cases_on `t'` >> simp[siw_read_choice_def]) >>
  rw[siw_read_choice_def,siw_choice_def]
QED

Definition siw_put_def:
  siw_put offer act = 71n::1::LENGTH offer::(offer ++ siw_choice act)
End

Definition siw_read_def:
  siw_read (a::v::n::tail) =
    (if a = 71 /\ v = 1 /\ n <= LENGTH tail then
       OPTION_MAP (λact. (TAKE n tail,act)) (siw_read_choice (DROP n tail))
     else NONE) /\
  siw_read _ = NONE
End

Theorem siw_word_roundtrip[simp]:
  siw_read (siw_put offer act) = SOME (offer,act)
Proof
  simp[siw_put_def,siw_read_def,TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND,siw_read_choice_exact,
       OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem siw_read_exact:
  siw_read words = SOME (offer,act) <=> words = siw_put offer act
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `words` >> simp[siw_read_def] >>
  Cases_on `t` >> simp[siw_read_def] >>
  Cases_on `t'` >> simp[siw_read_def,AllCaseEqs(),OPTION_MAP_EQ_SOME,siw_read_choice_exact] >>
  strip_tac >> gvs[siw_put_def,LENGTH_TAKE_EQ] >> metis_tac[TAKE_DROP]
QED

(* A gate can supply its own structural offer reader and semantic choice
   checker. The framed edit names the precise object that checker receives. *)
Definition siw_deliver_def:
  siw_deliver read_offer current select words =
    OPTION_BIND (siw_read words) (λ(pin,act).
      if read_offer pin = SOME current then select current act else NONE)
End

Theorem siw_deliver_exact:
  siw_deliver parse current select words = SOME effect <=>
  ?pin act. words = siw_put pin act /\ parse pin = SOME current /\ select current act = SOME effect
Proof
  simp[siw_deliver_def,OPTION_BIND_SOME,EXISTS_PROD,siw_read_exact,AllCaseEqs()] >>
  metis_tac[]
QED
