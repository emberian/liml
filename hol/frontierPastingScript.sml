Theory frontierPasting
Ancestors
  alist list option pair pred_set

(* A report carries a whole answer at an address. The answer may carry its
   proof identity. It may itself be an option, so proof of absence is a
   recorded answer, distinct from a missing observation. *)
Definition fp_supports_def:
  fp_supports cut tape <=> !q a. MEM (q,a) tape ==> cut q = SOME a
End

Definition fp_asserts_def:
  fp_asserts active tape q a <=> ?i. active i /\ MEM (q,a) (tape i)
End

Definition fp_compatible_def:
  fp_compatible active tape <=>
    !i j q a b. active i /\ active j /\ MEM (q,a) (tape i) /\ MEM (q,b) (tape j) ==> a = b
End

Definition fp_glue_def:
  fp_glue active tape q =
    if ?a. fp_asserts active tape q a then SOME (@a. fp_asserts active tape q a)
    else NONE
End

Definition fp_below_def:
  fp_below p q <=> !x a. p x = SOME a ==> q x = SOME a
End

Theorem fp_functional:
  fp_compatible active tape <=>
  !q a b. fp_asserts active tape q a /\ fp_asserts active tape q b ==> a = b
Proof
  simp[fp_compatible_def,fp_asserts_def] >> metis_tac[]
QED

Theorem fp_glue_none:
  fp_glue active tape q = NONE <=> ~?a. fp_asserts active tape q a
Proof
  rw[fp_glue_def] >> simp[]
QED

Theorem fp_says:
  fp_compatible active tape ==>
  ((fp_glue active tape q = SOME a) <=> fp_asserts active tape q a)
Proof
  rw[fp_functional,fp_glue_def] >> metis_tac[SELECT_AX]
QED

Theorem fp_least:
  fp_compatible active tape ==>
  ((!i. active i ==> fp_supports cut (tape i)) <=> fp_below (fp_glue active tape) cut)
Proof
  simp[fp_supports_def,fp_below_def] >>
  metis_tac[fp_says,fp_asserts_def]
QED

Theorem fp_effective:
  (?cut. !i. active i ==> fp_supports cut (tape i)) <=> fp_compatible active tape
Proof
  eq_tac
  >- (simp[fp_supports_def,fp_compatible_def] >> metis_tac[SOME_11])
  >> strip_tac >> qexists_tac `fp_glue active tape`
  >> metis_tac[fp_least,fp_below_def]
QED

(* Arbitrary data away from the observed union are the entire freedom in a
   global replay. Restricting a completion to those addresses is an inverse. *)
Definition fp_overlay_def:
  fp_overlay p outside q = case p q of NONE => outside q | SOME a => SOME a
End

Definition fp_away_def:
  fp_away p cut q = if p q = NONE then cut q else NONE
End

Triviality fp_overlay_away:
  (fp_overlay p (fp_away p cut) q = cut q) <=> !a. p q = SOME a ==> cut q = SOME a
Proof
  Cases_on `p q` >> simp[fp_overlay_def,fp_away_def] >> metis_tac[]
QED

Theorem fp_completion:
  fp_compatible active tape ==>
  ((!i. active i ==> fp_supports cut (tape i)) <=>
   fp_overlay (fp_glue active tape) (fp_away (fp_glue active tape) cut) = cut)
Proof
  strip_tac >> asm_simp_tac (srw_ss()) [fp_least,fp_below_def,FUN_EQ_THM,fp_overlay_away]
QED

Theorem fp_outside_inverse:
  (!q. p q <> NONE ==> outside q = NONE) ==>
  fp_away p (fp_overlay p outside) = outside
Proof
  strip_tac >> rw[FUN_EQ_THM] >> Cases_on `p x` >> simp[fp_away_def,fp_overlay_def]
QED

(* On a finite roster there is an executable consistency test. Its failure
   reports a concrete address and the two payloads that disagree there. *)
Definition fp_first_def:
  fp_first all [] = NONE /\
  fp_first all ((q,a)::rest) =
    case ALOOKUP all q of
      NONE => fp_first all rest
    | SOME b => if a = b then fp_first all rest else SOME (q,a,b)
End

Theorem fp_first_none:
  !xs. fp_first all xs = NONE <=>
       !q a b. MEM (q,a) xs /\ ALOOKUP all q = SOME b ==> a = b
Proof
  Induct >> simp[fp_first_def] >> Cases_on `h` >> Cases_on `ALOOKUP all q` >>
  asm_simp_tac (srw_ss()) [fp_first_def] >> rw[] >> metis_tac[SOME_11,NOT_NONE_SOME]
QED

Theorem fp_first_some:
  !xs. fp_first all xs = SOME (q,a,b) ==>
       MEM (q,a) xs /\ MEM (q,b) all /\ a <> b
Proof
  Induct >> simp[fp_first_def] >> Cases_on `h` >>
  rename1 `(k,v)::xs` >> simp[fp_first_def] >>
  Cases_on `ALOOKUP all k` >> simp[] >> rw[] >> gvs[] >>
  metis_tac[ALOOKUP_MEM]
QED

Definition fp_conflict_def:
  fp_conflict rows = fp_first (FLAT rows) (FLAT rows)
End

Definition fp_finite_def:
  fp_finite rows q = ALOOKUP (FLAT rows) q
End

Triviality fp_lookup:
  MEM (q,a) xs ==> ?b. ALOOKUP xs q = SOME b
Proof
  strip_tac >> Cases_on `ALOOKUP xs q` >> gvs[ALOOKUP_NONE,MEM_MAP] >> metis_tac[FST]
QED

Theorem fp_finite_none:
  fp_conflict rows = NONE <=> !r. MEM r rows ==> fp_supports (fp_finite rows) r
Proof
  simp[fp_conflict_def,fp_first_none,fp_supports_def,fp_finite_def,MEM_FLAT] >>
  metis_tac[fp_lookup,MEM_FLAT,SOME_11]
QED

Theorem fp_finite_effective:
  fp_conflict rows = NONE <=> ?cut. !r. MEM r rows ==> fp_supports cut r
Proof
  eq_tac >- metis_tac[fp_finite_none] >>
  simp[fp_conflict_def,fp_first_none,fp_supports_def,MEM_FLAT] >>
  metis_tac[ALOOKUP_MEM,MEM_FLAT,SOME_11]
QED

Theorem fp_conflict_witness:
  fp_conflict rows = SOME (q,a,b) ==>
  a <> b /\ ?r s. MEM r rows /\ MEM s rows /\ MEM (q,a) r /\ MEM (q,b) s
Proof
  simp[fp_conflict_def] >> metis_tac[fp_first_some,MEM_FLAT]
QED

Theorem fp_observed_absence:
  fp_conflict [[(q,NONE)];[(q,SOME v)]] = SOME (q,SOME v,NONE) /\
  fp_conflict [[(q,NONE)];[]] = NONE /\
  fp_finite [[(q,NONE)];[]] q = SOME NONE
Proof
  simp[fp_conflict_def,fp_first_def,fp_finite_def,ALOOKUP_def]
QED

Theorem fp_receipt_collision:
  p <> p' ==>
  fp_conflict [[(q,(v,p))];[(q,(v,p'))]] = SOME (q,(v,p'),(v,p)) /\
  fp_conflict [[(q,v)];[(q,v)]] = NONE
Proof
  simp[fp_conflict_def,fp_first_def,ALOOKUP_def]
QED

(* Each vat can name an address differently and see a projection of the
   full evidence kept there. The inverse image is then a genuine choice
   of witnesses at an address, even for a fully covered roster. *)
Definition fp_project_def:
  fp_project addr view cut i q = OPTION_MAP (view i q) (cut (addr i q))
End

Definition fp_reached_def:
  fp_reached active addr tape z <=>
    ?i q a. active i /\ addr i q = z /\ MEM (q,a) (tape i)
End

Definition fp_witness_def:
  fp_witness active addr view tape z x <=>
    !i q a. active i /\ addr i q = z /\ MEM (q,a) (tape i) ==> view i q x = a
End

Theorem fp_charts_at:
  (!i. active i ==> fp_supports (fp_project addr view cut i) (tape i)) <=>
  (!z. fp_reached active addr tape z ==>
       ?x. cut z = SOME x /\ fp_witness active addr view tape z x)
Proof
  simp[fp_project_def,fp_supports_def,fp_reached_def,fp_witness_def,OPTION_MAP_EQ_SOME] >>
  metis_tac[SOME_11]
QED

Theorem fp_chart_pasting:
  (?cut. !i. active i ==> fp_supports (fp_project addr view cut i) (tape i)) <=>
  (!z. fp_reached active addr tape z ==> ?x. fp_witness active addr view tape z x)
Proof
  simp[fp_charts_at] >> eq_tac >- metis_tac[] >>
  strip_tac >>
  qexists_tac `\z. if fp_reached active addr tape z then
                  SOME (@x. fp_witness active addr view tape z x) else NONE` >>
  simp[] >> metis_tac[SELECT_AX]
QED

Theorem fp_project_compose:
  fp_project outerAddr outerView (fp_project innerAddr innerView cut j) i =
  fp_project (\i q. innerAddr j (outerAddr i q))
    (\i q x. outerView i q (innerView j (outerAddr i q) x)) cut i
Proof
  rw[FUN_EQ_THM,fp_project_def] >>
  Cases_on `cut (innerAddr j (outerAddr i x))` >> simp[]
QED

(* A three-way monitor of two receipt bits. The readings "first bit is
   true", "second bit is true", and "the bits differ" are jointly
   impossible even though any two of the three can be realized. *)
Definition fp_bitview_def:
  fp_bitview i q (x:bool # bool) =
    if i = 0 then FST x else if i = 1 then SND x else FST x <> SND x
End

Theorem fp_three_views:
  ~(?cut. !i. i < 3 ==> fp_supports (fp_project (\i q. q) fp_bitview cut i) [(key,T)]) /\
  (!i. i < 3 ==> ?cut. !j. j < 3 /\ j <> i ==>
        fp_supports (fp_project (\i q. q) fp_bitview cut j) [(key,T)])
Proof
  simp[fp_supports_def,fp_project_def,fp_bitview_def,OPTION_MAP_EQ_SOME] >>
  conj_tac
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      first_x_assum (fn th => map_every (fn x => mp_tac (Q.SPEC x th)) [`0`,`1`,`2`]) >>
      simp[] >> metis_tac[SOME_11]) >>
  rw[] >> qexists_tac `\q. SOME (i <> 0,i <> 1)` >> rw[] >> decide_tac
QED
