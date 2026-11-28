Theory dependentCoordinateAuthority
Ancestors
  dependentFrameWarrant requestTransport requestTransportLaws list arithmetic logroot rich_list pair

(* Two bits per binary digit, low bit first, then a delimiter even for zero.
   rq_clock_code adds the high sentinel distinguishing an empty image. *)
Definition dc_nat_word_def:
  dc_nat_word (n:num) =
    if n = 0 then [F]
    else T::(n MOD 2 = 1)::dc_nat_word (n DIV 2)
Termination
  WF_REL_TAC `measure I` >> simp[DIV_LESS]
End

Definition dc_image_key_def:
  dc_image_key xs = rq_clock_code (FLAT (MAP dc_nat_word xs))
End

(* Compute the image key once for the whole observation footprint. *)
Definition dc_observation_facts_def:
  dc_observation_facts imageWords (observed:(num # num) list) =
    let k = dc_image_key imageWords in
      MAP (λp. (4 + FST p, k, SND p)) observed
End

(* A decoder is needed only for the proof. The trace prefix at a successful
   parse may be followed by any bit string, including another encoded word. *)
Definition dc_pop_word_def:
  dc_pop_word [] = NONE /\
  dc_pop_word (F::rest) = SOME (0n,rest) /\
  dc_pop_word [T] = NONE /\
  dc_pop_word (T::b::rest) =
    OPTION_MAP (λ(n,tail). (2 * n + (if b then 1 else 0),tail)) (dc_pop_word rest)
End

Theorem dc_pop_word_app:
  !n tail. dc_pop_word (dc_nat_word n ++ tail) = SOME (n,tail)
Proof
  recInduct dc_nat_word_ind >> rw[] >>
  once_rewrite_tac[dc_nat_word_def] >>
  Cases_on `n = 0` >> gvs[dc_pop_word_def] >>
  mp_tac (Q.SPEC `n` (SIMP_RULE (srw_ss())[] (Q.SPEC `2` DIVISION))) >>
  Cases_on `n MOD 2 = 1` >> simp[] >> `n MOD 2 < 2` by simp[] >> decide_tac
QED

Theorem dc_nat_word_nonempty:
  dc_nat_word n <> []
Proof once_rewrite_tac[dc_nat_word_def] >> rw[]
QED

Theorem dc_nat_word_delimited:
  dc_nat_word x ++ left = dc_nat_word y ++ right <=> x = y /\ left = right
Proof
  eq_tac >> rw[] >> pop_assum (mp_tac o AP_TERM ``dc_pop_word``) >>
  simp[dc_pop_word_app]
QED

Theorem dc_words_injective:
  !xs ys. FLAT (MAP dc_nat_word xs) = FLAT (MAP dc_nat_word ys) <=> xs = ys
Proof
  Induct >> Cases_on `ys` >> simp[dc_nat_word_delimited,dc_nat_word_nonempty]
QED

Theorem dc_image_key_injective:
  dc_image_key xs = dc_image_key ys <=> xs = ys
Proof simp[dc_image_key_def,rq_clock_faithful,dc_words_injective]
QED

Theorem dc_observation_exact:
  MEM (tag,k,v) (dc_observation_facts imageWords observed) <=>
    ?c. tag = 4 + c /\ k = dc_image_key imageWords /\ MEM (c,v) observed
Proof
  simp[dc_observation_facts_def,LET_THM,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem dc_observation_owner:
  MEM f (dc_observation_facts imageWords observed) /\
  MEM f (dc_observation_facts other observed') ==> imageWords = other
Proof
  PairCases_on `f` >> simp[dc_observation_exact] >> metis_tac[dc_image_key_injective]
QED

Theorem dc_frame_tags:
  MEM f (df_warrant_facts vs start pre post l w row) \/
  MEM f (df_reply_facts vs start pre post l a row) ==> FST f < 4
Proof
  simp[df_warrant_facts_def,df_reply_facts_def,LET_THM,rq_port_def,rq_bit_def] >>
  rw[] >> simp[]
QED

Theorem dc_observation_frame_separate:
  MEM f (dc_observation_facts imageWords observed) ==>
  ~MEM f (df_warrant_facts vs start pre post l w row) /\
  ~MEM f (df_reply_facts vs start pre post l a row)
Proof
  PairCases_on `f` >> simp[dc_observation_exact] >> strip_tac >>
  `~(FST (f0,f1,f2) < 4)` by simp[] >> metis_tac[dc_frame_tags]
QED

Theorem dc_nat_word_length:
  !n. LENGTH (dc_nat_word n) =
    1 + 2 * (if n = 0 then 0 else SUC (LOG2 n))
Proof
  recInduct dc_nat_word_ind >> gen_tac >> strip_tac >>
  once_rewrite_tac[dc_nat_word_def] >>
  Cases_on `n = 0` >> simp[] >>
  Cases_on `n = 1` >> gvs[] >>
  `2 <= n` by decide_tac >>
  `n DIV 2 <> 0` by simp[DIV_EQ_0] >>
  mp_tac (Q.SPECL [`2`,`n`] LOG_DIV) >> simp[] >> decide_tac
QED

Theorem dc_clock_code_range[local]:
  !bits. 2 ** LENGTH bits <= rq_clock_code bits /\
         rq_clock_code bits < 2 * (2 ** LENGTH bits)
Proof
  Induct >> simp[rq_clock_code_def,EXP] >>
  Cases_on `h` >> simp[rq_bit_def] >> decide_tac
QED

Theorem dc_image_key_size:
  LOG2 (dc_image_key xs) =
    SUM (MAP (λn. 1 + 2 * (if n = 0 then 0 else SUC (LOG2 n))) xs)
Proof
  `!bits. LOG2 (rq_clock_code bits) = LENGTH bits` by
    (gen_tac >> irule LOG2_UNIQUE >> simp[EXP,dc_clock_code_range]) >>
  simp[dc_image_key_def,LENGTH_FLAT,MAP_MAP_o,combinTheory.o_DEF,dc_nat_word_length]
QED
