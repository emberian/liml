Theory generativePortGrowthPolicy
Ancestors generativePortGrowthObservation generativePortGrowthFrame generativePortGrowth
          generativeFrame chartSafetyArena list rich_list arithmetic

Triviality gpg_inverse_observer:
  gpg_valid h inj old q ==>
  ((!t. P (gpg_pull q t) = P t) <=> (!t. P (gpg_send q t) = P t))
Proof
  strip_tac >> `0 < LENGTH q /\ cg_perm_ok (LENGTH q) (LENGTH q) q` by fs[gpg_valid_def] >>
  metis_tac[gpg_roundtrip]
QED

Triviality gpg_packed_observer:
  gpg_valid h inj old q ==>
  ((!t. P (gpg_send q t) = P t) <=>
   (!k. gpg_invariant (λx. P (k * LENGTH q + x)) q))
Proof
  strip_tac >> simp[gpg_invariant_def] >>
  `∀k a. a < LENGTH q ==> gpg_send q (k * LENGTH q + a) = k * LENGTH q + EL a q`
    by simp[gpg_send_def,gpg_map_packed,cg_nth_el] >>
  `0 < LENGTH q` by fs[gpg_valid_def] >>
  metis_tac[DIVISION]
QED

Definition gpg_reads_def:
  gpg_reads P q <=> !arriving. P (gpg_pull q arriving) = P arriving
End

(* Policy can read the entire returned proof-word, with separate behavior
   for every payload. Only fresh coordinates of the SAME payload orbit
   must agree. This uses the true inverse direction of an incoming reply. *)
Theorem gpg_all_returned_observers:
  gpg_valid h inj old big ==>
  ((!q. LENGTH q = LENGTH big /\ gpg_valid h inj old q ==> gpg_reads P q) <=>
    gpg_reads P big /\
    (!k x y. x < LENGTH big /\ y < LENGTH big /\ ~MEM x inj /\ ~MEM y inj ==>
       P (k * LENGTH big + x) = P (k * LENGTH big + y)))
Proof
  strip_tac >>
  `∀q. gpg_valid h inj old q ==> (gpg_reads P q ⇔
       ∀k. gpg_invariant (λx. P (k * LENGTH q + x)) q)`
    by metis_tac[gpg_reads_def,gpg_packed_observer,gpg_inverse_observer] >>
  `∀k. (∀q. LENGTH q = LENGTH big /\ gpg_valid h inj old q ==>
              gpg_invariant (λx. P (k * LENGTH big + x)) q) ⇔
          gpg_invariant (λx. P (k * LENGTH big + x)) big /\
          ∀x y. x < LENGTH big /\ y < LENGTH big /\ ~MEM x inj /\ ~MEM y inj ==>
            P (k * LENGTH big + x) = P (k * LENGTH big + y)`
    by (gen_tac >> drule (Q.INST [`P` |-> `λx. P (k * LENGTH big + x)`] gpg_all_lifts) >> simp[]) >>
  metis_tac[]
QED

(* Field five in an actual success receipt is the callback's selected
   output word. This specialization to an echo identifies exactly what
   each independent arrival can present to an observer. *)
Theorem gpg_echo_policy:
  EL 5 (gpg_result inj q key dest GFIncoming a) = gpg_pull q a
Proof simp[gpg_result_def,gf_answer_def,LET_THM]
QED
