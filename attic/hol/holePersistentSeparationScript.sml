Theory holePersistentSeparation
Ancestors
  holeFutureCertificate holeDonation replyProtocolObservation list rich_list
  pair option pred_set

(* The ordinary separating gift distinguishes two screens now. A persistent
   separator continues to distinguish them after every further donation.
   NONE means that no persistent separator exists; SOME [] is a certificate. *)
Definition hps_gift_def:
  hps_gift base NONE NONE = NONE /\
  hps_gift base NONE (SOME b) = SOME [] /\
  hps_gift base (SOME a) NONE = SOME [] /\
  hps_gift base (SOME (e,ds)) (SOME (h,es)) =
    if e = h then NONE else SOME (FILTER (λf. MEM f es /\ ~MEM f base) ds)
End

Triviality hps_single:
  !ds. ALL_DISTINCT ds /\ MEM f ds ==> FILTER ($= f) ds = [f]
Proof
  Induct >> simp[] >> rw[] >> gvs[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]
QED

(* Pay every obligation except f. A shared unpaid fact is itself a way to
   force the same missing-evidence observation on both sides. *)
Triviality hps_filter:
  !xs. (!x. MEM x xs ==> (P x <=> Q x)) ==> FILTER P xs = FILTER Q xs
Proof Induct >> simp[] >> metis_tac[]
QED

Triviality hps_leave:
  !ds. MEM f ds /\ ALL_DISTINCT ds /\ ~MEM f cut /\
       (!x. MEM x ds /\ x <> f ==> MEM x furtherFacts) /\ ~MEM f furtherFacts ==>
    FILTER (λx. ~MEM x (furtherFacts ++ cut)) ds = [f]
Proof
  rpt strip_tac >>
  `FILTER (λx. ~MEM x (furtherFacts ++ cut)) ds = FILTER ($= f) ds` by
    (irule hps_filter >> simp[] >> metis_tac[]) >>
  metis_tac[hps_single]
QED

Triviality hps_no_common:
  !xs ys. (!x. ~(MEM x xs /\ MEM x ys)) /\ xs = ys ==> xs = []
Proof Cases >> simp[] >> metis_tac[]
QED

Triviality hps_unjoined:
  e <> h /\ set ds INTER set es SUBSET set cut ==>
    rpo_at cut (SOME (e,ds)) <> rpo_at cut (SOME (h,es))
Proof
  strip_tac >>
  `!x. ~(MEM x (FILTER (λf. ~MEM f cut) ds) /\ MEM x (FILTER (λf. ~MEM f cut) es))`
    by (fs[SUBSET_DEF,MEM_FILTER] >> metis_tac[]) >>
  simp[rpo_at_def,LET_THM,NULL_EQ] >> rw[] >> metis_tac[hps_no_common]
QED

Triviality hps_pay_all:
  set ds SUBSET set cut ==> rpo_at cut (SOME (e,ds)) = RPOOpen e
Proof strip_tac >>
  `FILTER (λf. ~MEM f cut) ds = []` by fs[FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >>
  simp[rpo_at_def,LET_THM]
QED

Triviality hps_join_common:
  ALL_DISTINCT ds /\ ALL_DISTINCT es /\
  MEM f ds /\ MEM f es /\ ~MEM f cut ==>
  ?extension. rpo_at (extension ++ cut) (SOME (e,ds)) = rpo_at (extension ++ cut) (SOME (h,es))
Proof
  strip_tac >>
  qabbrev_tac `g = FILTER (λx. x <> f) (ds ++ es)` >>
  `~MEM f g /\ (!x. MEM x ds /\ x <> f ==> MEM x g) /\
   (!x. MEM x es /\ x <> f ==> MEM x g)` by simp[Abbr`g`,MEM_FILTER] >>
  `FILTER (λx. ~MEM x (g ++ cut)) ds = [f] /\ FILTER (λx. ~MEM x (g ++ cut)) es = [f]`
    by metis_tac[hps_leave] >>
  qexists_tac `g` >> simp[rpo_at_def,LET_THM]
QED

Theorem hps_valid_exact:
  ALL_DISTINCT ds /\ ALL_DISTINCT es ==>
  ((!extension. rpo_at (extension ++ cut) (SOME (e,ds)) <>
          rpo_at (extension ++ cut) (SOME (h,es))) <=>
   e <> h /\ set ds INTER set es SUBSET set cut)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (conj_tac
      >- (`set ds SUBSET set ((ds ++ es) ++ cut) /\ set es SUBSET set ((ds ++ es) ++ cut)`
            by simp[SUBSET_DEF] >> metis_tac[hps_pay_all])
      >> simp[SUBSET_DEF] >> metis_tac[hps_join_common])
  >> gen_tac >> irule hps_unjoined >> fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality hps_not_invalid:
  rpo_at cut (SOME (e,ds)) <> RPOInvalid
Proof simp[rpo_at_def,LET_THM] >> rw[]
QED

Triviality hps_invalid[simp]:
  rpo_at cut NONE = RPOInvalid
Proof simp[rpo_at_def]
QED

Triviality hps_lists_exact:
  ALL_DISTINCT ds /\ ALL_DISTINCT es ==>
  ((!extension. rpo_at ((extension ++ gift) ++ base) (SOME (e,ds)) <>
                rpo_at ((extension ++ gift) ++ base) (SOME (h,es))) <=>
   ?least. hps_gift base (SOME (e,ds)) (SOME (h,es)) = SOME least /\ set least SUBSET set gift)
Proof
  strip_tac >>
  `(!extension. rpo_at (extension ++ (gift ++ base)) (SOME (e,ds)) <>
                rpo_at (extension ++ (gift ++ base)) (SOME (h,es))) <=>
    e <> h /\ set ds INTER set es SUBSET set (gift ++ base)`
    by metis_tac[hps_valid_exact] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
  asm_rewrite_tac[] >> Cases_on `e = h` >> simp[hps_gift_def,SUBSET_DEF,MEM_FILTER] >>
  metis_tac[]
QED

Theorem hps_exact:
  ALL_DISTINCT (rpo_needs a) /\ ALL_DISTINCT (rpo_needs b) ==>
  ((!extension. rpo_at (extension ++ gift ++ base) a <> rpo_at (extension ++ gift ++ base) b) <=>
   ?least. hps_gift base a b = SOME least /\ set least SUBSET set gift)
Proof
  Cases_on `a` >> Cases_on `b`
  >- simp[hps_gift_def]
  >- (PairCases_on `x` >> simp[hps_gift_def,hps_not_invalid])
  >- (PairCases_on `x` >> simp[hps_gift_def,hps_not_invalid])
  >> PairCases_on `x` >> PairCases_on `x'` >> simp[] >> metis_tac[hps_lists_exact,APPEND_ASSOC]
QED

Theorem hps_view_needs:
  ALL_DISTINCT (rpo_needs (hfc_view G vs p slots w))
Proof
  simp[hfc_view_def,rpo_describe_def,LET_THM] >>
  BasicProvers.every_case_tac >> simp[all_distinct_nub] >> pairarg_tac >> simp[all_distinct_nub]
QED

(* Two particular fillings of the archived program at this input prefix.
   The quantification is over additions of evidence at the same receiver. *)
Theorem hps_resident_exact:
  (!furtherFacts. hfc_screen G vs p slots left (furtherFacts ++ gift ++ base) <>
         hfc_screen G vs p slots right (furtherFacts ++ gift ++ base)) <=>
  ?least. hps_gift base (hfc_view G vs p slots left) (hfc_view G vs p slots right) = SOME least /\
          set least SUBSET set gift
Proof
  simp_tac bool_ss [hfc_actual_screen] >> irule hps_exact >> simp[hps_view_needs]
QED

(* Separation is already visible at the empty cut. Paying g hides it.
   Paying f removes the last route to a future shared pending screen. *)
Theorem hps_rejoining_example:
  let f = (1n,2n,3n); g = (7n,8n,9n);
      a = SOME (RPOResult NONE 0,[f;g]); b = SOME (RPOResult NONE 1,[f])
  in hd_probe [] a b = [] /\ hps_gift [] a b = SOME [f] /\
     rpo_at [] a <> rpo_at [] b /\ rpo_at [g] a = rpo_at [g] b /\
     (!extension. rpo_at (extension ++ [f]) a <> rpo_at (extension ++ [f]) b)
Proof
  simp_tac bool_ss [LET_THM] >> rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC) >>
  gen_tac >> irule hps_unjoined >> simp[SUBSET_DEF] >> metis_tac[]
QED
