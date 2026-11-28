Theory observationJointController
Ancestors observationJointDialogue observationJointLift observationPositions rich_list list option pair arithmetic

(* A finite public controller folds the history to its current state.
   The actual answer, including an optional payload, selects its next state.
   Equality of private row ordinals is never assumed. *)
Definition ojs_pc_def:
  ojs_pc delta entry past = FOLDL (λc (q,r). delta c q r) entry past
End

Theorem ojs_snoc:
  ojs_pc delta entry (past ++ [(q,r)]) = delta (ojs_pc delta entry past) q r
Proof simp[ojs_pc_def,FOLDL_APPEND]
QED

Definition ojs_safe_def:
  ojs_safe 0 menu delta read finish see close c = (finish c = close c) /\
  ojs_safe (SUC n) menu delta read finish see close c =
   (finish c = close c /\
    EVERY (λq. read c q = see c q /\
      ojs_safe n menu delta read finish see close (delta c q (read c q))) (menu c))
End

Theorem ojs_specialization:
  !n past.
    ojd_same n (menu o ojs_pc delta entry) (read o ojs_pc delta entry)
      (finish o ojs_pc delta entry) (see o ojs_pc delta entry) (close o ojs_pc delta entry) past =
    ojs_safe n menu delta read finish see close (ojs_pc delta entry past)
Proof Induct >> simp[ojd_same_def,ojs_safe_def,ojs_snoc,combinTheory.o_DEF]
QED

(* The concrete checker has no search depth. Its certificate is any finite
   closed set of matched controls containing the initial control. *)
Definition ojs_cert_def:
  ojs_cert menu delta read finish see close entry states <=>
   MEM entry states /\
   EVERY (λc. finish c = close c /\ EVERY (λq. read c q = see c q /\
                           MEM (delta c q (read c q)) states) (menu c)) states
End

Theorem ojs_cert_sound:
  ojs_cert menu delta read finish see close entry states ==>
  !n c. MEM c states ==> ojs_safe n menu delta read finish see close c
Proof
  strip_tac >> Induct >> simp[ojs_safe_def,EVERY_MEM] >>
  fs[ojs_cert_def,EVERY_MEM] >> metis_tac[]
QED

Definition ojs_closed_def:
  ojs_closed controls menu delta read <=>
    !c q. MEM c controls /\ MEM q (menu c) ==> MEM (delta c q (read c q)) controls
End

Theorem ojs_forever:
  (!n. ojs_safe n menu delta read finish see close c) ==>
  finish c = close c /\
  !q. MEM q (menu c) ==> read c q = see c q /\
       !k. ojs_safe k menu delta read finish see close (delta c q (read c q))
Proof
  strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[ojs_safe_def]) >>
  rpt strip_tac >>
  qpat_x_assum `!n. _` (qspec_then `SUC k` mp_tac) >>
  simp[ojs_safe_def,EVERY_MEM] >> metis_tac[]
QED

Theorem ojs_cert_complete:
  MEM entry controls /\ ojs_closed controls menu delta read ==>
  ((?states. ojs_cert menu delta read finish see close entry states) <=>
    !n. ojs_safe n menu delta read finish see close entry)
Proof
  strip_tac >> eq_tac >- metis_tac[ojs_cert_sound,ojs_cert_def] >>
  strip_tac >>
  qexists_tac `FILTER (λc. !n. ojs_safe n menu delta read finish see close c) controls` >>
  simp[ojs_cert_def,EVERY_MEM,MEM_FILTER] >>
  fs[ojs_closed_def] >> metis_tac[ojs_forever]
QED

(* This is the all-depth source theorem for an open continuation. A checked
   closure suffices for every answer-dependent caller including its final
   extraction, even when the controller can follow cycles forever. *)
Theorem ojs_certificate_for_all_callers:
  MEM entry controls /\ ojs_closed controls menu delta read ==>
  ((?states. ojs_cert menu delta read finish see close entry states) <=>
   !asks. ojd_play asks (menu o ojs_pc delta entry) (read o ojs_pc delta entry)
            (finish o ojs_pc delta entry) [] =
          ojd_play asks (menu o ojs_pc delta entry) (see o ojs_pc delta entry)
            (close o ojs_pc delta entry) [])
Proof
  strip_tac >> drule_all ojs_cert_complete >> disch_then (qspecl_then [`see`,`finish`,`close`] SUBST1_TAC) >>
  `(!n. ojs_safe n menu delta read finish see close entry) <=>
    !n. ojd_same n (menu o ojs_pc delta entry) (read o ojs_pc delta entry)
       (finish o ojs_pc delta entry) (see o ojs_pc delta entry) (close o ojs_pc delta entry) []`
    by simp[ojs_specialization,ojs_pc_def] >>
  pop_assum SUBST1_TAC >> simp[ojd_all_continuations] >> metis_tac[LESS_EQ_REFL]
QED

(* For a fully open chart, asking one permitted coordinate tests exactly the
   physical indices filtered by the vector-lift method on the joined wire. *)
Triviality ojs_one_axis:
  ojd_same 1 (K coords) (λh q. f q) (K ()) (λh q. g q) (K ()) h =
    EVERY (λq. f q = g q) coords
Proof
  PURE_ONCE_REWRITE_TAC[DECIDE ``1n = SUC 0``] >> simp[ojd_same_def]
QED

Theorem ojs_vector_wire:
  sjl_width width source /\ sjl_width width target /\ i < LENGTH source ==>
  ojd_lands 1 (K (GENLIST I width)) (λi h q. EL q (SND (EL i source))) (K (K ()))
              (λj h q. EL q (SND (EL j target))) (K (K ())) (K (K T)) [i]
              (GENLIST I (LENGTH target)) [] = sjl_candidates source target i
Proof
  strip_tac >>
  `sjl_candidates source target i = sjl_intersect (GENLIST I width) source target i`
    by metis_tac[sjl_intersect_all] >>
  pop_assum SUBST1_TAC >>
  simp[ojd_lands_def,ojd_replays_def,sjl_intersect_def,
       ojs_one_axis,FILTER_EQ,EVERY_MEM] >>
  metis_tac[]
QED
