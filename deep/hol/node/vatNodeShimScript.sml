(*
  The CakeML shim establishes the journaling discipline: a program state
  that is about to run the shim, and that is a vat tree again whenever the
  shim returns with a record, is a vat tree.  This is the step that connects
  vatNode's tree-level crash refinement to CakeML code.
*)
Theory vatNodeShim
Ancestors
  itree itreeResidual vatNode vatProg vatShim itree_semantics
  itree_semanticsProps
Libs
  preamble

Theorem shim_vat_tree:
  shim_ready dst env lb ln b ∧
  (∀r. LENGTH r = 64 ∧ HD r = 1w ⇒
       vat_tree (interp benv (shim_done dst env cs locs p dcs lb r))) ⇒
  vat_tree (interp benv (shim_start dst env cs locs p dcs))
Proof
  strip_tac >> drule shim_tree >>
  disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] strip_assume_tac) >>
  `LENGTH b = 64` by gvs[shim_ready_def] >>
  simp[Once vat_tree_cases] >> rpt strip_tac >>
  first_x_assum (qspec_then `r0` mp_tac) >> simp[] >> strip_tac >> simp[] >>
  first_x_assum (qspec_then `x::q` mp_tac) >> simp[]
QED
