Theory presentedClockGrowth
Ancestors presentedClockObservation observerSectionExtension fiberSections alist list pred_set combin option relation

(* key identifies the observable block of each member in the receiving roster.
   Ports may rename or identify old members. Repeating a member in either
   enumeration has no effect on agreement. *)
Definition pcg_consistent_def:
  pcg_consistent xs key prop <=>
    !x y. MEM x xs /\ MEM y xs /\ key x = key y ==> prop x = prop y
End

Definition pcg_port_def:
  pcg_port old new j key prop next <=>
    pcg_consistent new key next /\ !x. MEM x old ==> next (j x) = prop x
End

Definition pcg_into_def:
  pcg_into old new j <=> !x. MEM x old ==> MEM (j x) new
End

Definition pcg_seed_def:
  pcg_seed xs key prop = ALOOKUP (MAP (λx. (key x, prop x)) xs)
End

Triviality pcg_seed_none:
  pcg_seed xs key prop c = NONE <=> c NOTIN IMAGE key (set xs)
Proof simp[pcg_seed_def,ALOOKUP_FAILS,MEM_MAP,IN_IMAGE] >> metis_tac[]
QED

Triviality pcg_seed_read:
  pcg_seed xs key prop c = SOME v ==> ?x. MEM x xs /\ key x = c /\ prop x = v
Proof
  rw[pcg_seed_def] >> drule ALOOKUP_MEM >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem pcg_seed_beta:
  pcg_consistent xs key prop /\ MEM x xs ==> pcg_seed xs key prop (key x) = SOME (prop x)
Proof
  strip_tac >> Cases_on `pcg_seed xs key prop (key x)`
  >- (fs[pcg_seed_none,IN_IMAGE] >> metis_tac[]) >>
  drule pcg_seed_read >> fs[pcg_consistent_def] >> metis_tac[]
QED

Theorem pcg_port_exact:
  pcg_into old new j ==>
  ((?next. pcg_port old new j key prop next) <=> pcg_consistent old (key o j) prop)
Proof
  strip_tac >> eq_tac
  >- (simp[pcg_into_def,pcg_port_def,pcg_consistent_def] >>
      fs[pcg_into_def] >> metis_tac[]) >>
  strip_tac >> qexists_tac `λy. THE (pcg_seed old (key o j) prop (key y))` >>
  simp[pcg_port_def,pcg_consistent_def] >> gen_tac >> strip_tac >>
  drule_all pcg_seed_beta >> simp[]
QED

(* Store exactly one value per receiving block. A record is NONE outside its
   finite carrier, so uniqueness and the bijection are literal HOL equality. *)
Definition pcg_release_def:
  pcg_release old new j key prop release <=>
    section_pi (IMAGE key (set new)) (λc w. T) release /\
    !x. MEM x old ==> release (key (j x)) = SOME (prop x)
End

Triviality pcg_seed_section:
  section_pi (IMAGE key (set xs)) (λc w. T) (pcg_seed xs key prop)
Proof simp[osx_section_cases,pcg_seed_none,GSYM IS_SOME_EXISTS,IS_SOME_EQ_NOT_NONE]
QED

Theorem pcg_release_exact:
  pcg_into old new j ==>
  ((?s. pcg_release old new j key prop s) <=> pcg_consistent old (key o j) prop)
Proof
  strip_tac >> eq_tac
  >- (simp[pcg_release_def,pcg_consistent_def] >> metis_tac[SOME_11]) >>
  strip_tac >> `?next. pcg_port old new j key prop next` by metis_tac[pcg_port_exact] >>
  qexists_tac `pcg_seed new key next` >> fs[pcg_port_def,pcg_into_def] >>
  simp[pcg_release_def,pcg_seed_section] >> metis_tac[pcg_seed_beta]
QED

Theorem pcg_quotient_exact:
  equivalence R /\ pcg_into old new j ==>
  ((?s. pcg_release old new j R prop s) <=>
    !x y. MEM x old /\ MEM y old /\ R (j x) (j y) ==> prop x = prop y)
Proof strip_tac >> simp[pcg_release_exact,pcg_consistent_def] >> fs[ALT_equivalence] >> metis_tac[]
QED

Theorem pcg_presented_exact:
  pcg_into old points j ==>
  ((?s. pcg_release old points j (pco_related points names pos neg relations) prop s) <=>
   !x y. MEM x old /\ MEM y old /\ pco_related points names pos neg relations (j x) (j y) ==>
         prop x = prop y)
Proof strip_tac >> simp[pcg_release_exact,pcg_consistent_def,pco_class_eq]
QED

Triviality pcg_restrict_seed:
  pcg_consistent xs key prop ==>
  (osx_restrict (IMAGE key (set xs)) s = pcg_seed xs key prop <=>
   !x. MEM x xs ==> s (key x) = SOME (prop x))
Proof
  strip_tac >> eq_tac
  >- (simp[FUN_EQ_THM,osx_restrict_def] >> strip_tac >> gen_tac >> strip_tac >>
      first_x_assum (qspec_then `key x` mp_tac) >>
      `key x IN IMAGE key (set xs)` by (simp[IN_IMAGE] >> metis_tac[]) >> simp[pcg_seed_beta]) >>
  strip_tac >> simp[FUN_EQ_THM,osx_restrict_def] >> gen_tac >> IF_CASES_TAC
  >- (fs[IN_IMAGE] >> gvs[] >> metis_tac[pcg_seed_beta]) >> simp[Once EQ_SYM_EQ,pcg_seed_none,IN_IMAGE]
QED

Theorem pcg_free_blocks:
  pcg_into old new j /\ pcg_consistent old (key o j) prop ==>
  BIJ (osx_patch (IMAGE (key o j) (set old)) (pcg_seed old (key o j) prop))
      (section_pi (IMAGE key (set new) DIFF IMAGE (key o j) (set old)) (λc w. T))
      {s | pcg_release old new j key prop s}
Proof
  strip_tac >>
  `IMAGE (key o j) (set old) SUBSET IMAGE key (set new)`
     by (fs[pcg_into_def,SUBSET_DEF,IN_IMAGE] >> metis_tac[]) >>
  `IMAGE (key o j) (set old) UNION IMAGE key (set new) = IMAGE key (set new)`
     by metis_tac[SUBSET_UNION_ABSORPTION] >>
  `{s | pcg_release old new j key prop s} =
   {s | section_pi (IMAGE (key o j) (set old) UNION IMAGE key (set new)) (λc w. T) s /\
        osx_restrict (IMAGE (key o j) (set old)) s = pcg_seed old (key o j) prop}`
     by simp[pcg_release_def,pcg_restrict_seed] >>
  pop_assum SUBST1_TAC >> irule osx_extension_bij >> simp[pcg_seed_section]
QED

(* With a fixed final property, intermediate values are forced on the entire
   intermediate roster by pullback along k. This adds exactly one test to the
   direct port, even when k fails to preserve intermediate identifications. *)
Theorem pcg_two_ports:
  pcg_into old mid j ==>
  ((?next. pcg_port old mid j key prop next /\ pcg_port mid dst k final next out) <=>
   pcg_port old dst (k o j) final prop out /\ pcg_consistent mid key (out o k))
Proof
  simp[pcg_port_def,pcg_consistent_def,pcg_into_def] >> strip_tac >> eq_tac
  >- metis_tac[] >> strip_tac >> qexists_tac `out o k` >> simp[]
QED

Theorem pcg_composition:
  pcg_into old mid j /\ pcg_into mid dst k /\ pcg_consistent mid key (final o k) ==>
  ((?next. pcg_port old mid j key prop next /\ pcg_port mid dst k final next out) <=>
   pcg_port old dst (k o j) final prop out)
Proof
  strip_tac >> simp[pcg_two_ports] >>
  fs[pcg_consistent_def,pcg_port_def,pcg_into_def] >> metis_tac[]
QED

Theorem pcg_release_port:
  pcg_into old new j ==>
  (pcg_release old new j key prop s <=>
   section_pi (IMAGE key (set new)) (λc w. T) s /\
   pcg_port old new j key prop (λx. THE (s (key x))))
Proof
  simp[pcg_release_def,pcg_port_def,pcg_consistent_def,pcg_into_def] >>
  strip_tac >> eq_tac
  >- (strip_tac >> simp[]) >> strip_tac >> simp[] >> gen_tac >> strip_tac >>
  `key (j x) IN IMAGE key (set new)` by (simp[IN_IMAGE] >> metis_tac[]) >>
  `?w. s (key (j x)) = SOME w` by metis_tac[osx_section_cases] >>
  first_x_assum (qspec_then `x` mp_tac) >> simp[]
QED

Triviality pcg_get:
  section_pi (IMAGE key (set xs)) (λc w. T) s /\ MEM x xs ==>
  s (key x) = SOME (THE (s (key x)))
Proof
  strip_tac >> `key x IN IMAGE key (set xs)` by (simp[IN_IMAGE] >> metis_tac[]) >>
  `?w. s (key x) = SOME w` by metis_tac[osx_section_cases] >> simp[]
QED

(* Both stages publish records. The middle record, decoded at its actual
   class, must agree with every final value to which its roster is carried. *)
Theorem pcg_release_chain:
  pcg_into old mid j /\ pcg_into mid dst k ==>
  ((?r. pcg_release old mid j key prop r /\
        pcg_release mid dst k final (λx. THE (r (key x))) s) <=>
   pcg_release old dst (k o j) final prop s /\
   pcg_consistent mid key (λy. THE (s (final (k y)))))
Proof
  strip_tac >> eq_tac
  >- (simp[pcg_release_def,pcg_consistent_def] >> strip_tac >> fs[pcg_into_def]) >>
  simp[pcg_release_def] >> strip_tac >> qabbrev_tac `v = λy. THE (s (final (k y)))` >>
  qexists_tac `pcg_seed mid key v` >> simp[pcg_seed_section] >>
  `!x. MEM x old ==> v (j x) = prop x` by (simp[Abbr`v`] >> metis_tac[THE_DEF]) >>
  conj_tac
  >- (rpt strip_tac >> `MEM (j x) mid` by metis_tac[pcg_into_def] >> metis_tac[pcg_seed_beta]) >>
  rpt strip_tac >> simp[pcg_seed_beta,Abbr`v`] >> irule pcg_get >>
  qexists_tac `dst` >> fs[pcg_into_def]
QED

Theorem pcg_chosen_intermediate:
  pcg_into mid dst k /\ pcg_port old mid j key prop next ==>
  ((?out. pcg_port mid dst k final next out) <=>
    !x y. MEM x mid /\ MEM y mid /\ final (k x) = final (k y) ==> next x = next y)
Proof simp[pcg_port_exact,pcg_consistent_def]
QED

(* At the middle cut, assigning T to the new member is locally permitted.
   At the final cut members 0 and 1 become indistinguishable. *)
Theorem pcg_choice_can_fail:
  pcg_port [0n] [0;1] I I (K F) (λx. x = 1) /\
  pcg_port [0n] [0;1;2] I (λx. x = 2) (K F) (K F) /\
  ~(?out. pcg_port [0n;1] [0;1;2] I (λx. x = 2) (λx. x = 1) out)
Proof
  rpt conj_tac >- simp[pcg_port_def,pcg_consistent_def] >- simp[pcg_port_def,pcg_consistent_def] >>
  strip_tac >> fs[pcg_port_def,pcg_consistent_def] >>
  qpat_x_assum `!x y. _` (qspecl_then [`0`,`1`] mp_tac) >>
  qpat_x_assum `!x. _` (fn th => map_every mp_tac [Q.SPEC `0` th,Q.SPEC `1` th]) >> simp[]
QED
