Theory replyExperimentWord
Ancestors replyExperimentGame replyExperimentDepth replyExperimentSearch replyExperimentPolicyRound
          replyExperimentPolicy replyExperimentRound replyAdaptiveCuts replyAdaptive
          replyProtocolObservation list rich_list arithmetic pair option combin

(* The sends form one numerical word with arbitrarily large, correlated
   coordinates. Evidence repairs are synthesized from each *actual*
   intermediate field. This gives one symbolic path per word rather than
   the cross product of a candidate menu at each field. *)
Definition rew_tape_def:
  rew_tape d xs fs e ys gs [] = res_probe d xs fs e ys gs /\
  rew_tape d xs fs e ys gs (x::tail) =
    case res_probe d xs fs e ys gs of SOME ms => SOME ms | NONE =>
    case rex_open d xs fs of NONE => NONE | SOME(addr,need) =>
      res_branch (λz ls rs. rew_tape d (xs ++ [z]) ls e (ys ++ [z]) rs tail) addr need fs gs x
End

Definition rew_bad_def:
  rew_bad d xs fs e ys gs [] = (rex_res d xs fs <> rex_res e ys gs) /\
  rew_bad d xs fs e ys gs (x::tail) =
    (rex_res d xs fs <> rex_res e ys gs \/
     case rex_open d xs fs of NONE => F | SOME(addr,need) =>
       (rpa_admits (need ++ fs) addr x <> rpa_admits (need ++ gs) addr x \/
        let funded = rex_fund addr x need fs gs in
          rew_bad d (xs ++ [x]) (funded ++ fs) e (ys ++ [x]) (funded ++ gs) tail))
End

Theorem rew_tape_none:
  !word xs fs ys gs. rew_tape d xs fs e ys gs word = NONE <=> ~rew_bad d xs fs e ys gs word
Proof
  Induct >- simp[rew_tape_def,rew_bad_def,res_probe_none] >>
  rpt gen_tac >> Cases_on `res_probe d xs fs e ys gs` >> simp[rew_tape_def,rew_bad_def] >>
  Cases_on `rex_open d xs fs` >> simp[] >> TRY (PairCases_on `x`) >>
  simp[res_branch_none,LET_THM] >> metis_tac[res_probe_none,NOT_SOME_NONE]
QED

Theorem rew_tape_witness:
  !word xs fs ys gs ms. EVERY (λz. MEM z alphabet) word /\
     rew_tape d xs fs e ys gs word = SOME ms ==>
     res_witness alphabet (LENGTH word) d xs fs e ys gs ms
Proof
  Induct >- simp[rew_tape_def,res_head_witness] >>
  rpt gen_tac >> reverse (Cases_on `res_probe d xs fs e ys gs`)
  >- (simp[rew_tape_def] >> metis_tac[res_head_witness]) >>
  Cases_on `rex_open d xs fs` >> simp[rew_tape_def] >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  irule res_child_witness >> fs[res_probe_none] >>
  qexistsl_tac [`λz ls rs. rew_tape d (xs ++ [z]) ls e (ys ++ [z]) rs word`,`h`] >> simp[]
QED

Theorem rew_tape_sound:
  rew_tape d xs fs e ys gs word = SOME ms ==>
  rpa_trace (rex_view d) (xs,fs) ms <> rpa_trace (rex_view e) (ys,gs) ms
Proof
  strip_tac >>
  `EVERY (λz. MEM z word) word` by simp[EVERY_MEM] >>
  imp_res_tac rew_tape_witness >> fs[res_witness_def]
QED

Definition rew_good_def:
  rew_good n d xs fs e ys gs <=> !word. LENGTH word = n ==> ~rew_bad d xs fs e ys gs word
End

Triviality rew_words:
  (!w:num list. LENGTH w = SUC n ==> P w) <=> !x tail. LENGTH tail = n ==> P(x::tail)
Proof eq_tac >> strip_tac >- (rpt strip_tac >> first_assum irule >> simp[]) >>
  Cases >> simp[]
QED

Theorem rew_good_zero:
  rew_good 0 d xs fs e ys gs <=> rex_res d xs fs = rex_res e ys gs
Proof simp[rew_good_def,rew_bad_def]
QED

Theorem rew_good_step:
  rew_good (SUC n) d xs fs e ys gs <=>
  rex_res d xs fs = rex_res e ys gs /\
  !addr need x. rex_open d xs fs = SOME(addr,need) ==>
    (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) /\
    rew_good n d (xs ++ [x]) (rex_fund addr x need fs gs ++ fs)
               e (ys ++ [x]) (rex_fund addr x need fs gs ++ gs)
Proof
  rewrite_tac[rew_good_def] >>
  rewrite_tac[BETA_RULE (Q.INST [`P` |-> `λword. ~rew_bad d xs fs e ys gs word`] rew_words),rew_bad_def] >>
  Cases_on `rex_open d xs fs` >> simp[] >>
  TRY (PairCases_on `x`) >> simp[LET_THM] >>
  `LENGTH (REPLICATE n 0n) = n` by simp[] >> metis_tac[]
QED

Triviality rew_all_good:
  !n xs fs ys gs. rac_same (rex_view d) (xs,fs) (rex_view e) (ys,gs) ==> rew_good n d xs fs e ys gs
Proof
  Induct >- (simp[rew_good_zero] >> metis_tac[rex_round_exact]) >>
  simp[rew_good_step] >> rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP (iffLR rex_round_exact)) >>
  simp[] >> metis_tac[]
QED

Triviality rew_menus:
  !n xs fs ys gs. rew_good n d xs fs e ys gs ==>
  res_agree alphabet n (rex_view d) (xs,fs) (rex_view e) (ys,gs)
Proof
  Induct >- simp[rew_good_zero,res_agree_zero] >>
  simp[rew_good_step,res_agree_test] >> metis_tac[]
QED

Triviality rew_some_menu:
  !ms. ?alphabet. EVERY (res_allowed alphabet) ms
Proof
  gen_tac >> qexists_tac `MAP (λm. case m of RPADonate g => 0 | RPASend x => x) ms` >>
  simp[EVERY_MEM] >> Cases >> simp[MEM_MAP] >> strip_tac >> qexists_tac `RPASend n` >> simp[]
QED

Theorem rew_source_complete:
  rac_same (rpa_pin G vs p past) (xs,fs) (rpa_pin H ws q other) (ys,gs) <=>
  !word. LENGTH word = red_bound G vs p past xs H ws q other ys ==>
    ~rew_bad (λsuffix. rpo_describe G vs p (past ++ suffix)) xs fs
             (λsuffix. rpo_describe H ws q (other ++ suffix)) ys gs word
Proof
  rewrite_tac[GSYM rew_good_def] >> eq_tac >- metis_tac[rew_all_good,rex_pin_source] >>
  strip_tac >> rw[rac_same_def] >>
  qspec_then `ms` strip_assume_tac rew_some_menu >>
  metis_tac[rew_menus,rex_pin_source,red_complete]
QED
