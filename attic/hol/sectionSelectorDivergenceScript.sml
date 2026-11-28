Theory sectionSelectorDivergence
Ancestors sectionAttenuationSelector sectionDisclosure sectionDisclosureInterface list pair

(* The two runs agree on every argument and answer before they reach the
   same disputed question. Both journals contain the answer they got at
   their own cut. This is stronger than knowing a distinguishing method
   exists independently on each side. *)
Definition ssd_split_def:
  ssd_split methods left right l r <=>
    ?prefix q xs ys.
      l = prefix ++ (q,sd_read left q)::xs /\
      r = prefix ++ (q,sd_read right q)::ys /\
      sdi_installed methods q /\ sd_read left q <> sd_read right q
End

Triviality ssd_head:
  sdi_installed methods q /\ sd_read left q <> sd_read right q ==>
    ssd_split methods left right ((q,sd_read left q)::l) ((q,sd_read right q)::r)
Proof
  rw[ssd_split_def] >> qexists_tac `[]` >> simp[] >> metis_tac[]
QED

Triviality ssd_tail:
  ssd_split m l r xs ys ==> ssd_split m l r (h::xs) (h::ys)
Proof
  rw[ssd_split_def] >> qexists_tac `h::prefix` >> simp[] >> metis_tac[]
QED

Theorem ssd_selector_first_divergence:
  !n past. sas_select n m l choose past <> sas_select n m r choose past ==>
    ssd_split m l r (FST (sas_select n m l choose past)) (FST (sas_select n m r choose past))
Proof
  Induct >> simp[sas_select_def] >>
  gen_tac >> Cases_on `choose past` >> simp[] >>
  Cases_on `sdi_installed m s` >> simp[] >>
  Cases_on `sas_select n m l choose (past ++ [(s,sd_read l s)])` >>
  Cases_on `sas_select n m r choose (past ++ [(s,sd_read r s)])` >> simp[] >>
  Cases_on `sd_read l s = sd_read r s`
  >- (first_x_assum (qspec_then `past ++ [(s,sd_read r s)]` mp_tac) >>
      gvs[] >> metis_tac[ssd_tail]) >>
  metis_tac[ssd_head]
QED

(* A common replay of all the old addresses can reveal the earlier cut's
   invalidation, while missing the question which separates its two successors. *)
Theorem ssd_fresh_fork:
  EVERY (λq. sd_read l q = sd_read r q) old /\
  sas_select n m l choose past <> sas_select n m r choose past ==>
  ?prefix q xs ys. ~MEM q old /\
    FST (sas_select n m l choose past) = prefix ++ (q,sd_read l q)::xs /\
    FST (sas_select n m r choose past) = prefix ++ (q,sd_read r q)::ys /\
    sdi_installed m q /\ sd_read l q <> sd_read r q
Proof
  rw[EVERY_MEM] >> drule ssd_selector_first_divergence >> rw[ssd_split_def] >>
  metis_tac[]
QED
