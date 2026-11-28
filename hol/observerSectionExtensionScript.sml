Theory observerSectionExtension
Ancestors fiberSections fiberEvidence scopedObservationImage observerRefoliation
          option pred_set

(* Domains are images of readings. section_pi stores the selected witness
   at each reading and has a unique NONE extension outside that image. *)
Definition osx_restrict_def:
  osx_restrict A s z = if z IN A then s z else NONE
End

Definition osx_patch_def:
  osx_patch A s d z = if z IN A then s z else d z
End

Theorem osx_section_cases:
  section_pi A fam s <=>
    (!z. z IN A ==> ?w. s z = SOME w /\ fam z w) /\
    (!z. z NOTIN A ==> s z = NONE)
Proof simp[section_pi_cases,SPECIFICATION]
QED

Theorem osx_restrict_section:
  section_pi B fam s /\ A SUBSET B ==> section_pi A fam (osx_restrict A s)
Proof
  simp[osx_section_cases,osx_restrict_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem osx_restrict_compose:
  osx_restrict A (osx_restrict B s) = osx_restrict (A INTER B) s
Proof
  rw[FUN_EQ_THM] >> Cases_on `x IN A` >> simp[osx_restrict_def]
QED

Theorem osx_patch_section:
  section_pi A fam s /\ section_pi (B DIFF A) fam d ==>
  section_pi (A UNION B) fam (osx_patch A s d)
Proof
  simp[osx_section_cases,osx_patch_def] >> metis_tac[]
QED

Theorem osx_patch_old:
  section_pi A fam s ==> osx_restrict A (osx_patch A s d) = s
Proof
  rw[osx_section_cases,FUN_EQ_THM] >> Cases_on `x IN A` >> simp[osx_restrict_def,osx_patch_def]
QED

Theorem osx_patch_fresh:
  section_pi (B DIFF A) fam d ==>
  osx_restrict (B DIFF A) (osx_patch A s d) = d
Proof
  rw[osx_section_cases,FUN_EQ_THM] >> Cases_on `x IN A` >> Cases_on `x IN B` >> simp[osx_restrict_def,osx_patch_def]
QED

Theorem osx_split_patch:
  section_pi (A UNION B) fam t ==>
  osx_patch A (osx_restrict A t) (osx_restrict (B DIFF A) t) = t
Proof
  rw[osx_section_cases,FUN_EQ_THM] >> Cases_on `x IN A` >> Cases_on `x IN B` >> simp[osx_restrict_def,osx_patch_def]
QED

(* The inverse reads the supplied donor back from the finished archive.
   Neither direction chooses a witness or enumerates the observations. *)
Theorem osx_extension_bij:
  section_pi A fam s ==>
  BIJ (osx_patch A s) (section_pi (B DIFF A) fam)
    {t | section_pi (A UNION B) fam t /\ osx_restrict A t = s}
Proof
  strip_tac >> simp[BIJ_IFF_INV,SPECIFICATION] >> conj_tac
  >- metis_tac[osx_patch_section,osx_patch_old] >>
  qexists_tac `osx_restrict (B DIFF A)` >>
  `(B DIFF A) SUBSET (A UNION B)` by SET_TAC[] >>
  metis_tac[osx_restrict_section,osx_patch_fresh,osx_split_patch]
QED

(* Visiting B and then C and taking their union give identical full records
   if the two supplied increments are assembled in that same order. *)
Theorem osx_sequential_patch:
  osx_patch (A UNION B) (osx_patch A s b) c =
  osx_patch A s (osx_patch (B DIFF A) b c)
Proof
  rw[FUN_EQ_THM] >> Cases_on `x IN A` >> simp[osx_patch_def]
QED

Theorem osx_sequential_donors:
  section_pi (B DIFF A) fam b /\ section_pi (C DIFF (A UNION B)) fam c ==>
  section_pi ((B UNION C) DIFF A) fam (osx_patch (B DIFF A) b c)
Proof
  strip_tac >>
  `C DIFF (A UNION B) = (C DIFF A) DIFF (B DIFF A) /\
   (B UNION C) DIFF A = (B DIFF A) UNION (C DIFF A)` by SET_TAC[] >>
  metis_tac[osx_patch_section]
QED

(* A revised acceptance rule can disallow the witness actually recorded.
   Another inhabitant of that fiber cannot discharge this requirement. *)
Definition osx_retained_def:
  osx_retained A V s <=> !z w. z IN A /\ s z = SOME w ==> V z w
End

Theorem osx_recheck:
  section_pi A fam s ==>
  (section_pi A V s <=> osx_retained A V s)
Proof
  rewrite_tac[osx_section_cases,osx_retained_def] >> strip_tac >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      `?u. s z = SOME u /\ V z u` by metis_tac[] >> gvs[]) >>
  strip_tac >> conj_tac >> metis_tac[]
QED

Theorem osx_revised_extension:
  section_pi A fam s ==>
  ((?t. section_pi (A UNION B) V t /\ osx_restrict A t = s) <=>
     osx_retained A V s /\ ?d. section_pi (B DIFF A) V d)
Proof
  strip_tac >>
  `A SUBSET A UNION B /\ B DIFF A SUBSET A UNION B` by SET_TAC[] >>
  eq_tac >> strip_tac
  >- metis_tac[osx_restrict_section,osx_recheck] >>
  qexists_tac `osx_patch A s d` >> metis_tac[osx_recheck,osx_patch_section,osx_patch_old]
QED

(* Each incoming observation may require its own common witness shared by
   every receiving point that reads it. On the old image the archived
   witness is fixed, including when additional points now read that value. *)
Theorem osx_reader_overlap:
  section_pi (oro_support f X) fam s /\
  (!x. x IN X ==> s (f x) = SOME (saved x)) ==>
  (osx_retained (oro_support f X)
      (witness_at (λx. x IN X) f saved (λy. y IN Y) g accepts) s <=>
   !x y. x IN X /\ y IN Y /\ f x = g y ==> accepts y (saved x))
Proof
  simp[osx_retained_def,oro_support_def,IN_IMAGE,witness_at_def] >>
  metis_tac[SOME_11]
QED

Theorem osx_section_cong:
  (!z w. z IN A ==> (fam z w <=> alt z w)) ==>
  (section_pi A fam d <=> section_pi A alt d)
Proof simp[osx_section_cases] >> metis_tac[]
QED

Theorem osx_reader_new:
  section_pi (oro_new (oro_support f X) (oro_support g Y))
      (witness_at (λx. x IN X) f saved (λy. y IN Y) g accepts) d <=>
  section_pi (oro_new (oro_support f X) (oro_support g Y))
      (λz w. !y. y IN Y /\ g y = z ==> accepts y w) d
Proof
  irule osx_section_cong >> simp[oro_readers,witness_at_def] >> metis_tac[]
QED

Theorem osx_two_reader_extension:
  section_pi (oro_support f X) fam s /\
  (!x. x IN X ==> s (f x) = SOME (saved x)) ==>
  ((?t. section_pi (oro_support f X UNION oro_support g Y)
          (witness_at (λx. x IN X) f saved (λy. y IN Y) g accepts) t /\
        osx_restrict (oro_support f X) t = s) <=>
   (!x y. x IN X /\ y IN Y /\ f x = g y ==> accepts y (saved x)) /\
   ?d. section_pi (oro_new (oro_support f X) (oro_support g Y))
         (λz w. !y. y IN Y /\ g y = z ==> accepts y w) d)
Proof
  strip_tac >>
  qpat_assum `section_pi _ _ _` (fn th => rewrite_tac[MATCH_MP osx_revised_extension th]) >>
  drule_all osx_reader_overlap >> strip_tac >>
  asm_simp_tac std_ss [GSYM oro_new_def,osx_reader_new]
QED

(* A fresh section in HOL is mathematical data. For executable donors see
   interactionFieldDialogue.ifd_program_section (mover, filler and reply
   prefixes) and scopedRepairAdmission.rrs_native_ground (supplied receipts,
   prior selections and the local verifier at the receiving cut).

   Tables carry the actual ordered candidates. The observable donor domain
   is exactly the reported gained list, including the empty-list case. *)
Theorem osx_checked_readers_bij:
  soi_compare f xs g ys = SOME (left,right,gained,lost) /\
  section_pi (set (MAP SND left)) fam s ==>
  BIJ (osx_patch (set (MAP SND left)) s) (section_pi (set gained) fam)
    {t | section_pi (set (MAP SND left) UNION set (MAP SND right)) fam t /\
         osx_restrict (set (MAP SND left)) t = s}
Proof
  simp[soi_compare_exact,soi_unseen_set,oro_new_def,osx_extension_bij]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "observerSectionExtension");
