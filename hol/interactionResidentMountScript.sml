Theory interactionResidentMount
Ancestors interactionResident interactionNet arithmetic list option pair alist

(* Source mounting runs two independent controls. Routing needs the exposed
   signature; the wire cannot inspect the process's private successors. *)
Definition irm_private_def:
  irm_private (RRPort label event branches) =
    RRNode label event (MAP (λ(tag,arity). (tag,arity,0)) branches)
End

Definition irm_label_def:
  irm_label (RRPort label event branches) = label
End

Definition irm_site_def:
  irm_site wire get (s,wpc) =
    case get s of NONE => NONE | SOME port =>
      case oEL wpc wire of NONE => NONE | SOME row =>
        OPTION_MAP (λv. (port,v)) (ALOOKUP row (irm_label port))
End

Definition irm_expose_def:
  irm_expose (port,v) = rr_expose (irm_private port) v
End

Definition irm_wrap_get_def:
  irm_wrap_get wire get s = OPTION_MAP irm_expose (irm_site wire get s)
End

Definition irm_wrap_advance_def:
  irm_wrap_advance wire get adv (s,wpc) msg =
    case irm_site wire get (s,wpc) of NONE => NONE | SOME (port,v) =>
    case rr_route (irm_private port) v msg of NONE => NONE | SOME (inner,nextw) =>
      OPTION_MAP (λnexts. (nexts,nextw)) (adv s inner)
End

(* This relation applies to source controls of any type. In particular an
   entire independently interpreted inner stack may be under the next wire. *)
Definition irm_implements_def:
  irm_implements get adv good pack code <=>
    !s. good s ==> pack s < LENGTH code /\ get s = rr_offer code (pack s) /\
      !msg. rr_advance code (pack s) msg = OPTION_MAP pack (adv s msg) /\
        !t. adv s msg = SOME t ==> good t
End

Definition irm_erase_def:
  irm_erase (edges : (num # num # num) list) = MAP (λ(k,a,p). (k,a,0n)) edges
End

Triviality irm_private_signature:
  irm_private (rr_signature (RRNode name event edges)) = RRNode name event (irm_erase edges)
Proof
  simp[irm_private_def,rr_signature_def,irm_erase_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[FORALL_PROD]
QED

Triviality irm_erase_signature:
  rr_signature (irm_private (rr_signature n)) = rr_signature n
Proof
  Cases_on `n` >> simp[irm_private_signature,irm_erase_def,rr_signature_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[FORALL_PROD]
QED

Triviality irm_erase_lookup:
  !edges. ALOOKUP (irm_erase edges) tag = OPTION_MAP (λ(a,p). (a,0n)) (ALOOKUP edges tag)
Proof
  Induct >> simp[irm_erase_def] >> gen_tac >> PairCases_on `h` >> fs[irm_erase_def] >> rw[]
QED

Triviality irm_erase_arity:
  FST (rr_branch (irm_erase edges) tag) = FST (rr_branch edges tag)
Proof
  simp[rr_branch_def,irm_erase_lookup] >> Cases_on `ALOOKUP edges tag` >> simp[] >>
  Cases_on `x` >> simp[]
QED

Theorem irm_exposed_port:
  irm_expose (rr_signature n,v) = rr_expose n v
Proof
  Cases_on `n` >> Cases_on `v` >> simp[irm_expose_def,irm_private_signature,rr_expose_def,irm_erase_arity]
QED

Theorem irm_public_route:
  rr_route (irm_private (rr_signature n)) v msg = rr_route n v msg
Proof
  Cases_on `n` >> rename1 `RRNode name event edges` >> Cases_on `v` >> rename1 `RRView outer routes` >>
  Cases_on `msg` >> rename1 `RRMsg expect tag fields` >>
  `rr_signature (RRNode name event (irm_erase edges)) = rr_signature (RRNode name event edges)`
      by metis_tac[irm_erase_signature,irm_private_signature] >>
  simp[rr_route_def,irm_private_signature,rr_expose_def,irm_erase_arity,irm_erase_lookup] >>
  Cases_on `ALOOKUP routes tag` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `ALOOKUP edges x0` >> simp[] >> PairCases_on `x` >> simp[]
QED

Triviality irm_select:
  rr_compatible width (RRNode name event edges) (RRView label routes) /\
  ALOOKUP routes k = SOME (tag,wpc) ==> IS_SOME (ALOOKUP edges tag) /\ wpc < width
Proof
  rw[rr_compatible_def] >> `MEM (k,tag,wpc) routes` by metis_tac[ALOOKUP_MEM] >>
  fs[EVERY_MEM] >> first_x_assum drule >> simp[]
QED

Theorem irm_route_bound:
  rr_compatible width n v /\ rr_route n v msg = SOME (inner,wpc) ==> wpc < width
Proof
  Cases_on `n` >> Cases_on `v` >> Cases_on `msg` >>
  simp[rr_route_def,AllCaseEqs()] >> metis_tac[irm_select]
QED

(* Check the external port, route constructor, inherited arity, and next
   addresses on both sides. A wire may repeat an inner destination. *)
Theorem irm_mapped_reply:
  rr_compatible width n v ==>
    rr_reply (rr_mapped width n v) msg =
    case rr_route n v msg of NONE => NONE | SOME (inner,nextw) =>
      OPTION_MAP (λnext. next * width + nextw) (rr_reply n inner)
Proof
  Cases_on `n` >> rename1 `RRNode name event edges` >> Cases_on `v` >> rename1 `RRView label routes` >>
  Cases_on `msg` >> rename1 `RRMsg expect tag fields` >> strip_tac >>
  `rr_signature (RRNode label event (MAP (λ(k,d). (k,rr_link width edges d)) routes)) =
   rr_expose (RRNode name event edges) (RRView label routes)`
    by metis_tac[rr_signature_mapped,rr_mapped_def] >>
  simp[rr_reply_def,rr_mapped_def,rr_route_def,ALOOKUP_MAP] >>
  Cases_on `expect = rr_expose (RRNode name event edges) (RRView label routes)` >> simp[] >>
  Cases_on `ALOOKUP routes tag` >> simp[] >> PairCases_on `x` >> simp[] >>
  `IS_SOME (ALOOKUP edges x0)` by metis_tac[irm_select] >>
  Cases_on `ALOOKUP edges x0` >> fs[] >> PairCases_on `x` >> simp[rr_link_def,rr_branch_def,rr_reply_def] >>
  rw[] >> fs[rr_reply_def,MULT_COMM]
QED
