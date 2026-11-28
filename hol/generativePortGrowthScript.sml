Theory generativePortGrowth
Ancestors chartSafetyArena presentedClockPermutation requestTicketAction generativeFrame
          list rich_list indexedLists sorting arithmetic

(* inj[j] is the address where old j lives after the fiber grows.  The
   two rows are full forward actions; arbitrary permutations need a
   genuinely inverse callback action. *)
Definition gpg_valid_def:
  gpg_valid (home:num) inj old big <=>
    home < LENGTH old /\ 0 < LENGTH big /\ LENGTH inj = LENGTH old /\
    ALL_DISTINCT inj /\ EVERY (λa. a < LENGTH big) inj /\
    cg_perm_ok (LENGTH old) (LENGTH old) old /\ cg_perm_ok (LENGTH big) (LENGTH big) big /\
    EVERY (λj. cg_nth 0 big (cg_nth 0 inj j) = cg_nth 0 inj (cg_nth 0 old j))
          (COUNT_LIST (LENGTH old))
End

Theorem gpg_valid_exact:
  gpg_valid h inj old big <=>
    h < LENGTH old /\ 0 < LENGTH big /\ LENGTH inj = LENGTH old /\
    (!x. x < LENGTH inj ==> EL x inj < LENGTH big) /\
    (!x y. x < LENGTH inj /\ y < LENGTH inj /\ EL x inj = EL y inj ==> x = y) /\
    PERM old (COUNT_LIST (LENGTH old)) /\ PERM big (COUNT_LIST (LENGTH big)) /\
    (!x. x < LENGTH old ==> EL (EL x inj) big = EL (EL x old) inj)
Proof
  simp[gpg_valid_def,EVERY_MEM,MEM_COUNT_LIST,cg_perm_list,EL_ALL_DISTINCT_EL_EQ] >>
  eq_tac >> rpt strip_tac >>
  metis_tac[MEM_EL,MEM_COUNT_LIST,PERM_MEM_EQ,cg_nth_el]
QED

Theorem gpg_row:
  cg_perm_ok (LENGTH p) (LENGTH p) p /\ j < LENGTH p ==>
  cg_nth 0 p j = EL j p /\ EL j p < LENGTH p /\
  findi j p < LENGTH p /\ findi (cg_nth 0 p j) p = j /\
  cg_nth 0 p (findi j p) = j
Proof
  simp[cg_perm_ok_def,EVERY_MEM,MEM_COUNT_LIST,cg_nth_el] >>
  metis_tac[MEM_EL,MEM_findi,EL_findi,findi_EL,cg_nth_el]
QED

Definition gpg_map_def:
  gpg_map m n f ticket =
    if m = 0 then 0 else (ticket DIV m) * n + f (ticket MOD m)
End
Definition gpg_embed_def:
  gpg_embed inj big = gpg_map (LENGTH inj) (LENGTH big) (cg_nth 0 inj)
End
Definition gpg_send_def:
  gpg_send p = gpg_map (LENGTH p) (LENGTH p) (cg_nth 0 p)
End
Definition gpg_pull_def:
  gpg_pull p = gpg_map (LENGTH p) (LENGTH p) (λx. findi x p)
End
Definition gpg_origin_def:
  gpg_origin (inj:num list) (big:num list) t =
    if NULL big then NONE else
    let x = t MOD LENGTH big in if MEM x inj then
      SOME ((t DIV LENGTH big) * LENGTH inj + findi x inj) else NONE
End

Theorem gpg_map_packed:
  a < m ==> gpg_map m n f (k * m + a) = k * n + f a
Proof Cases_on `m = 0` >> simp[gpg_map_def,DIV_MULT,MOD_MULT]
QED

Theorem gpg_roundtrip_packed:
  cg_perm_ok (LENGTH p) (LENGTH p) p /\ a < LENGTH p ==>
  gpg_pull p (gpg_send p (k * LENGTH p + a)) = k * LENGTH p + a /\
  gpg_send p (gpg_pull p (k * LENGTH p + a)) = k * LENGTH p + a
Proof
  strip_tac >> drule_all gpg_row >> strip_tac >>
  PURE_REWRITE_TAC[gpg_send_def,gpg_pull_def] >> ASM_SIMP_TAC std_ss [gpg_map_packed] >> metis_tac[]
QED

Theorem gpg_roundtrip:
  cg_perm_ok (LENGTH p) (LENGTH p) p /\ 0 < LENGTH p ==>
  gpg_pull p (gpg_send p t) = t /\ gpg_send p (gpg_pull p t) = t
Proof metis_tac[DIVISION,gpg_roundtrip_packed]
QED

Theorem gpg_restriction_packed:
  gpg_valid h inj old big /\ a < LENGTH old ==>
  gpg_send big (gpg_embed inj big (k * LENGTH old + a)) =
  gpg_embed inj big (gpg_send old (k * LENGTH old + a))
Proof
  strip_tac >> drule (gpg_valid_exact |> EQ_IMP_RULE |> fst) >> strip_tac >>
  `cg_perm_ok (LENGTH old) (LENGTH old) old` by fs[gpg_valid_def] >>
  `EL a inj < LENGTH big /\ EL a old < LENGTH old` by metis_tac[gpg_row] >>
  PURE_REWRITE_TAC[gpg_embed_def,gpg_send_def] >>
  ASM_SIMP_TAC std_ss [gpg_map_packed,cg_nth_el]
QED

Theorem gpg_restriction:
  gpg_valid h inj old big ==> gpg_send big (gpg_embed inj big t) =
    gpg_embed inj big (gpg_send old t)
Proof
  strip_tac >> `0 < LENGTH old` by fs[gpg_valid_def] >>
  metis_tac[DIVISION,gpg_restriction_packed]
QED

Theorem gpg_inverse_restriction:
  gpg_valid h inj old big ==> gpg_pull big (gpg_embed inj big t) =
    gpg_embed inj big (gpg_pull old t)
Proof
  strip_tac >>
  `0 < LENGTH old /\ 0 < LENGTH big /\ cg_perm_ok (LENGTH old) (LENGTH old) old /\
   cg_perm_ok (LENGTH big) (LENGTH big) big` by fs[gpg_valid_def] >>
  metis_tac[gpg_roundtrip,gpg_restriction]
QED

Theorem gpg_origin_packed:
  a < LENGTH big /\ MEM a inj ==>
  gpg_origin inj big (k * LENGTH big + a) = SOME (k * LENGTH inj + findi a inj)
Proof Cases_on `big` >> simp[gpg_origin_def,LET_THM,DIV_MULT,MOD_MULT]
QED

Theorem gpg_surviving_packed:
  gpg_valid h inj old big /\ a < LENGTH inj ==>
  gpg_origin inj big (gpg_embed inj big (k * LENGTH inj + a)) = SOME (k * LENGTH inj + a)
Proof
  strip_tac >>
  `ALL_DISTINCT inj /\ (∀x. MEM x inj ==> x < LENGTH big)` by fs[gpg_valid_def,EVERY_MEM] >>
  `MEM (EL a inj) inj` by metis_tac[MEM_EL] >>
  `EL a inj < LENGTH big` by metis_tac[] >>
  ASM_SIMP_TAC std_ss [gpg_embed_def,gpg_map_packed,cg_nth_el,gpg_origin_packed,findi_EL]
QED

Theorem gpg_surviving_origin:
  gpg_valid h inj old big ==> gpg_origin inj big (gpg_embed inj big t) = SOME t
Proof
  strip_tac >> `0 < LENGTH inj` by fs[gpg_valid_def] >>
  metis_tac[DIVISION,gpg_surviving_packed]
QED

Theorem gpg_with_no_old_address:
  0 < LENGTH big ==> (gpg_origin inj big t = NONE <=> ~MEM (t MOD LENGTH big) inj)
Proof Cases_on `big` >> simp[gpg_origin_def,LET_THM]
QED

Theorem gpg_two_port:
  (gpg_send (if odd_swaps w then [1;0] else [0;1]) t = rq_ticket_move w t) /\
  (gpg_pull (if odd_swaps w then [1;0] else [0;1]) t = rq_ticket_move w t)
Proof
  `t MOD 2 < 2` by simp[] >>
  `t MOD 2 = 0 \/ t MOD 2 = 1` by decide_tac >>
  Cases_on `odd_swaps w` >> gvs[gpg_send_def,gpg_pull_def,gpg_map_def,findi_def,
    cg_nth_def,rq_ticket_move_def,rq_flip_ticket_def] >>
  mp_tac (Q.SPEC `t` (MATCH_MP DIVISION (DECIDE ``0 < 2``))) >> decide_tac
QED
