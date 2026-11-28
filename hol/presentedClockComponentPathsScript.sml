Theory presentedClockComponentPaths
Ancestors presentedClockComponents list rich_list relation pair arithmetic

(* Edges outside the roster are ignored by the component fold. The path
   semantics admits either orientation of each remaining edge. *)
Definition pcp_link_def:
  pcp_link n es x y <=>
    x < n /\ y < n /\ (MEM (x,y) es \/ MEM (y,x) es)
End

Theorem pcp_filter_edges:
  !es. pcp_components n (FILTER (λ(x,y). x < n /\ y < n) es) = pcp_components n es
Proof
  Induct_on `es` using SNOC_INDUCT >> simp[] >> PairCases >>
  rw[FILTER_SNOC] >> simp[pcp_join_def]
QED

Triviality pcp_path_symmetric:
  !x y. RTC (pcp_link n es) x y ==> RTC (pcp_link n es) y x
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >> rpt strip_tac >>
  metis_tac[pcp_link_def,RTC_SINGLE,RTC_TRANS]
QED

Theorem pcp_path_label:
  !x y. RTC (pcp_link n es) x y ==>
    EL x (pcp_components n es) = EL y (pcp_components n es)
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >> rpt strip_tac >>
  metis_tac[pcp_link_def,pcp_components_edge]
QED

Theorem pcp_path_to_root:
  x < n ==> RTC (pcp_link n es) x (EL x (pcp_components n es))
Proof
  strip_tac >>
  `EVERY (λ(a,b). RTC (pcp_link n es) a b)
      (FILTER (λ(a,b). a < n /\ b < n) es)`
    by (simp[EVERY_MEM,FORALL_PROD,MEM_FILTER] >> metis_tac[pcp_link_def,RTC_SINGLE]) >>
  mp_tac (Q.INST [`R` |-> `RTC (pcp_link n es)`] pcp_components_sound) >>
  impl_tac >- metis_tac[RTC_REFL,RTC_TRANS,pcp_path_symmetric] >>
  disch_then (qspecl_then [`FILTER (λ(a,b). a < n /\ b < n) es`,`x`] mp_tac) >>
  simp[pcp_filter_edges]
QED

Theorem pcp_components_path:
  x < n /\ y < n ==>
  (EL x (pcp_components n es) = EL y (pcp_components n es) <=>
   RTC (pcp_link n es) x y)
Proof metis_tac[pcp_path_label,pcp_path_to_root,pcp_path_symmetric,RTC_TRANS]
QED
