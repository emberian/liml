Theory scopedGrantBisim
Ancestors continuationFiniteFusion continuationShortestProbe continuationProbe list option arithmetic pair

(* A successful prefix is observable at the packet boundary. The two
   residual indices are local to their respective models. *)
Definition sgb_run_def:
  sgb_run (step:num -> 'a -> num option) x [] = SOME x /\
  sgb_run step x (a::w) = OPTION_BIND (step x a) (λz. sgb_run step z w)
End

Definition sgb_diff_def:
  sgb_diff l x r y w <=>
    (IS_SOME (sgb_run l x w) <> IS_SOME (sgb_run r y w))
End

Definition sgb_agree_def:
  sgb_agree a l x r y <=> !w. EVERY (λi. MEM i a) w ==> ~sgb_diff l x r y w
End

Definition sgb_valid_def:
  sgb_valid a states (step:num -> 'a -> num option) <=>
    EVERY (λx. EVERY (λi. case step x i of NONE => T | SOME z => MEM z states) a) states
End

Theorem sgb_valid_exact:
  sgb_valid a states step <=>
  !x i z. MEM x states /\ MEM i a /\ step x i = SOME z ==> MEM z states
Proof
  simp[sgb_valid_def,EVERY_MEM] >> eq_tac >> strip_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `x` mp_tac) >> simp[] >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  Cases_on `step x i` >> simp[] >> metis_tac[]
QED

Definition sgb_row_def:
  sgb_row a l r rows (x,y) <=> EVERY (λi. cff_succ rows (l x i) (r y i)) a
End

Definition sgb_certificate_def:
  sgb_certificate a l r rows <=> EVERY (sgb_row a l r rows) rows
End

Definition sgb_iter_def:
  sgb_iter a l r n base = cff_iter (sgb_row a l r) n base
End

Definition sgb_table_def:
  sgb_table a ls l rs r =
    sgb_iter a l r (LENGTH ls * LENGTH rs) (cdp_pairs ls rs)
End

Theorem sgb_emits_certificate:
  sgb_certificate a l r (sgb_table a ls l rs r)
Proof
  simp[sgb_certificate_def,sgb_table_def,sgb_iter_def,GSYM FILTER_EQ_ID] >>
  irule cff_fixed >> simp[]
QED

Theorem sgb_sound:
  sgb_certificate a l r rows ==>
  !w x y. EVERY (λi. MEM i a) w /\ MEM (x,y) rows ==> ~sgb_diff l x r y w
Proof
  strip_tac >> Induct >- simp[sgb_diff_def,sgb_run_def] >>
  rpt strip_tac >>
  `cff_succ rows (l x h) (r y h)` by
    (fs[sgb_certificate_def,EVERY_MEM] >>
     first_x_assum (qspec_then `(x,y)` mp_tac) >> simp[sgb_row_def,EVERY_MEM]) >>
  Cases_on `l x h` >> Cases_on `r y h` >> gvs[sgb_diff_def,sgb_run_def,cff_succ_def] >>
  metis_tac[]
QED

Definition sgb_bound_def:
  sgb_bound a l x r y n <=>
    !w. LENGTH w <= n /\ EVERY (λi. MEM i a) w ==> ~sgb_diff l x r y w
End

Triviality sgb_weaker:
  n <= m /\ sgb_bound a l x r y m ==> sgb_bound a l x r y n
Proof simp[sgb_bound_def] >> metis_tac[LESS_EQ_TRANS]
QED

Triviality sgb_head:
  MEM i a /\ sgb_bound a l x r y (SUC n) ==> IS_SOME (l x i) = IS_SOME (r y i)
Proof
  rw[sgb_bound_def] >> first_x_assum (qspec_then `[i]` mp_tac) >>
  Cases_on `l x i` >> Cases_on `r y i` >> simp[sgb_diff_def,sgb_run_def]
QED

Triviality sgb_tail:
  MEM i a /\ sgb_bound a l x r y (SUC n) /\ l x i = SOME u /\ r y i = SOME v ==>
  sgb_bound a l u r v n
Proof
  rw[sgb_bound_def] >> first_x_assum (qspec_then `i::w` mp_tac) >>
  simp[sgb_diff_def,sgb_run_def]
QED

(* After d refinement rounds, any pair agreeing through d steps still
   occurs. The invariant quantifies over the original finite state lists. *)
Definition sgb_keeps_def:
  sgb_keeps a ls l rs r d rows <=>
    !x y. MEM x ls /\ MEM y rs /\ sgb_bound a l x r y d ==> MEM (x,y) rows
End

Triviality sgb_pass:
  sgb_valid a ls l /\ sgb_valid a rs r /\ sgb_keeps a ls l rs r d rows ==>
  sgb_keeps a ls l rs r (SUC d) (FILTER (sgb_row a l r rows) rows)
Proof
  simp[sgb_keeps_def,MEM_FILTER,sgb_valid_exact] >> rpt strip_tac
  >- (simp[sgb_row_def,EVERY_MEM] >> rpt strip_tac >>
      `IS_SOME (l x i) = IS_SOME (r y i)` by metis_tac[sgb_head] >>
      Cases_on `l x i` >> Cases_on `r y i` >> gvs[cff_succ_def] >>
      metis_tac[sgb_tail])
  >> metis_tac[sgb_weaker,LESS_EQ_SUC_REFL]
QED

Triviality sgb_keeps_weaker:
  n <= m /\ sgb_keeps a ls l rs r n rows ==> sgb_keeps a ls l rs r m rows
Proof simp[sgb_keeps_def] >> metis_tac[sgb_weaker]
QED

Triviality sgb_refinement:
  !n d rows. sgb_valid a ls l /\ sgb_valid a rs r /\ sgb_keeps a ls l rs r d rows ==>
    sgb_keeps a ls l rs r (d+n) (sgb_iter a l r n rows)
Proof
  Induct >- simp[sgb_iter_def,cff_iter_def] >>
  rpt gen_tac >> strip_tac >>
  simp[sgb_iter_def,cff_iter_def,LET_THM] >>
  Cases_on `FILTER (sgb_row a l r rows) rows = rows` >> simp[]
  >- (irule sgb_keeps_weaker >> qexists_tac `d` >> simp[]) >>
  `d + SUC n = SUC d + n` by decide_tac >>
  metis_tac[sgb_pass,sgb_iter_def]
QED

Theorem sgb_product_bound:
  sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs ==>
  (MEM (x,y) (sgb_table a ls l rs r) <=> sgb_bound a l x r y (LENGTH ls * LENGTH rs))
Proof
  strip_tac >> eq_tac
  >- (simp[sgb_bound_def] >> metis_tac[sgb_emits_certificate,sgb_sound]) >>
  strip_tac >>
  `sgb_keeps a ls l rs r 0 (cdp_pairs ls rs)` by simp[sgb_keeps_def] >>
  mp_tac (Q.SPECL [`LENGTH (ls:num list) * LENGTH (rs:num list)`,`0`,`cdp_pairs (ls:num list) (rs:num list)`] sgb_refinement) >>
  simp[sgb_keeps_def,sgb_table_def] >> metis_tac[]
QED

Theorem sgb_decides:
  sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs ==>
    (MEM (x,y) (sgb_table a ls l rs r) <=> sgb_agree a l x r y)
Proof
  strip_tac >> eq_tac
  >- (simp[sgb_agree_def] >> metis_tac[sgb_emits_certificate,sgb_sound]) >>
  simp[sgb_product_bound,sgb_bound_def,sgb_agree_def]
QED

(* Inspect lengths in increasing order. Positive comparisons use the
   polynomial-size certificate and do not enumerate words. This witness
   search has an explicit finite limit even for inequivalent inputs. *)
Definition sgb_seek_def:
  sgb_seek 0 alphabet d = csp_level 0 alphabet d /\
  sgb_seek (SUC n) alphabet d = case sgb_seek n alphabet d of
    SOME w => SOME w | NONE => csp_level (SUC n) alphabet d
End

Triviality sgb_seek_none:
  !n. sgb_seek n a d = NONE <=>
      !w. LENGTH w <= n /\ EVERY (λi. MEM i a) w ==> ~d w
Proof
  Induct >- simp[sgb_seek_def,csp_level_none] >>
  simp[sgb_seek_def,AllCaseEqs(),csp_level_none] >>
  metis_tac[LESS_EQ_IFF_LESS_SUC,LESS_EQ_REFL,LESS_EQ_SUC_REFL,LESS_EQ_TRANS,
            DECIDE ``!k n. k <= SUC n <=> k <= n \/ k = SUC n``]
QED

Triviality sgb_seek_hit:
  !n w. sgb_seek n a d = SOME w ==>
    LENGTH w <= n /\ EVERY (λi. MEM i a) w /\ d w /\
    !q. EVERY (λi. MEM i a) q /\ LENGTH q < LENGTH w ==> ~d q
Proof
  Induct >- (simp[sgb_seek_def] >> rpt strip_tac >> imp_res_tac csp_level_sound >> gvs[]) >>
  gen_tac >> simp[sgb_seek_def] >>
  Cases_on `sgb_seek n a d` >> simp[]
  >- (strip_tac >> imp_res_tac csp_level_sound >> fs[sgb_seek_none] >>
      metis_tac[LESS_EQ_REFL,LESS_EQ_IFF_LESS_SUC]) >>
  metis_tac[LESS_EQ_SUC_REFL,LESS_EQ_TRANS]
QED

Definition sgb_compare_def:
  sgb_compare a ls l x rs r y =
    if ~(sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs) then NONE else
    let rows = sgb_table a ls l rs r in
      if MEM (x,y) rows then SOME (INL rows) else
      OPTION_MAP INR (sgb_seek (LENGTH ls * LENGTH rs) a (sgb_diff l x r y))
End

Theorem sgb_equal:
  sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs ==>
  (sgb_agree a l x r y <=>
   ?rows. sgb_compare a ls l x rs r y = SOME (INL rows) /\
          sgb_certificate a l r rows /\ MEM (x,y) rows)
Proof
  strip_tac >>
  `(sgb_agree a l x r y <=> MEM (x,y) (sgb_table a ls l rs r))` by metis_tac[sgb_decides] >>
  simp[sgb_compare_def,LET_THM] >>
  Cases_on `MEM (x,y) (sgb_table a ls l rs r)` >>
  simp[OPTION_MAP_EQ_SOME,sgb_emits_certificate]
QED

Theorem sgb_separates:
  sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs /\ ~sgb_agree a l x r y ==>
  ?w. sgb_compare a ls l x rs r y = SOME (INR w) /\
    LENGTH w <= LENGTH ls * LENGTH rs /\ EVERY (λi. MEM i a) w /\ sgb_diff l x r y w /\
    !q. EVERY (λi. MEM i a) q /\ LENGTH q < LENGTH w ==> ~sgb_diff l x r y q
Proof
  strip_tac >>
  `~MEM (x,y) (sgb_table a ls l rs r)` by metis_tac[sgb_decides] >>
  `~sgb_bound a l x r y (LENGTH ls * LENGTH rs)` by metis_tac[sgb_product_bound] >>
  Cases_on `sgb_seek (LENGTH ls * LENGTH rs) a (sgb_diff l x r y)`
  >- fs[sgb_seek_none,sgb_bound_def] >>
  simp[sgb_compare_def,LET_THM] >> metis_tac[sgb_seek_hit]
QED

Theorem sgb_rejects_invalid:
  sgb_compare a ls l x rs r y = NONE <=>
    ~(sgb_valid a ls l /\ sgb_valid a rs r /\ MEM x ls /\ MEM y rs)
Proof
  reverse eq_tac >- simp[sgb_compare_def] >>
  CCONTR_TAC >> fs[] >> Cases_on `sgb_agree a l x r y` >>
  metis_tac[sgb_equal,sgb_separates,NOT_SOME_NONE]
QED
