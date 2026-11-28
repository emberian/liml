Theory conversionSourceScope
Ancestors
  conversionSource arithmetic list pair

(* Number of inhabited cuts required to name a particular frame. Cut zero
   is the current cut; the first archived one is one step further back. *)
Definition css_depth_def[simp]:
  css_depth CSNow = 1n /\
  css_depth (CSPast k) = SUC (SUC k)
End

(* The minimum number of fresh frames of a completed syntactic branch.
   Primitive refusals are terminal and are not counted as completions. *)
Definition css_gain_def[simp]:
  css_gain CSId = 0n /\
  css_gain (CSDo ph a) = 1n /\
  css_gain (CSSeq p q) = css_gain p + css_gain q /\
  css_gain (CSIf ph k v t f) = MIN (css_gain t) (css_gain f)
End

Definition css_need_def[simp]:
  css_need CSId = 0n /\
  css_need (CSDo ph a) = css_depth ph /\
  css_need (CSSeq p q) = MAX (css_need p) (css_need q - css_gain p) /\
  css_need (CSIf ph k v t f) = MAX (css_depth ph) (MAX (css_need t) (css_need f))
End

Theorem css_check_seq:
  css_need (CSSeq p q) <= n <=>
  css_need p <= n /\ css_need q <= n + css_gain p
Proof
  simp[MAX_LE] >> decide_tac
QED

Theorem css_check_if:
  css_need (CSIf ph k v p q) <= n <=>
  css_depth ph <= n /\ css_need p <= n /\ css_need q <= n
Proof
  simp[MAX_LE] >> decide_tac
QED

(* A path records each selected phase and whether a successful request adds
   a frame. This abstracts from correlations between predicate values; both
   arms are considered when checking an archive against arbitrary domains. *)
Definition css_path_def:
  (css_path CSId xs <=> (xs = [])) /\
  (css_path (CSDo ph a) xs <=> (xs = [(ph,T)])) /\
  (css_path (CSSeq p q) xs <=>
    (?l r. css_path p l /\ css_path q r /\ xs = l ++ r)) /\
  (css_path (CSIf ph k v p q) xs <=>
    (?rest. xs = (ph,F)::rest /\ (css_path p rest \/ css_path q rest)))
End

Definition css_added_def[simp]:
  css_added [] = 0n /\
  css_added ((ph,b)::xs) = (if b then 1n else 0n) + css_added xs
End

Definition css_safe_def[simp]:
  (css_safe n [] <=> T) /\
  (css_safe n ((ph,b)::xs) <=> css_depth ph <= n /\ css_safe (if b then SUC n else n) xs)
End

Theorem css_added_append[simp]:
  !l r. css_added (l ++ r) = css_added l + css_added r
Proof
  Induct >> simp[] >> PairCases >> simp[] >> decide_tac
QED

Theorem css_safe_append[simp]:
  !l n r. css_safe n (l ++ r) <=> css_safe n l /\ css_safe (n + css_added l) r
Proof
  Induct >> simp[] >> PairCases >> Cases_on `h1` >> simp[] >> REWRITE_TAC[CONJ_ASSOC,DECIDE ``SUC n + m = n + (m + 1)``]
QED

Theorem css_safe_mono:
  !xs m n. m <= n /\ css_safe m xs ==> css_safe n xs
Proof
  Induct >> simp[] >> PairCases >> Cases_on `h1` >> simp[] >> metis_tac[LESS_EQ_TRANS,LESS_EQ_MONO]
QED


Definition css_short_def:
  css_short CSId = [] /\
  css_short (CSDo ph a) = [(ph,T)] /\
  css_short (CSSeq p q) = css_short p ++ css_short q /\
  css_short (CSIf ph k v p q) =
    (ph,F)::(if css_gain p <= css_gain q then css_short p else css_short q)
End

Theorem css_short_gain[simp]:
  !p. css_added (css_short p) = css_gain p
Proof
  Induct >> rw[css_short_def,MIN_DEF] >> decide_tac
QED

Theorem css_short_path[simp]:
  !p. css_path p (css_short p)
Proof
  Induct >> rw[css_short_def,css_path_def] >> metis_tac[]
QED

Theorem css_gain_lower:
  !p xs. css_path p xs ==> css_gain p <= css_added xs
Proof
  Induct >> rw[css_path_def] >> gvs[MIN_DEF] >> res_tac >> decide_tac
QED

Definition css_all_def:
  css_all n p <=> !xs. css_path p xs ==> css_safe n xs
End

Theorem css_all_seq:
  css_all n (CSSeq p q) <=> css_all n p /\ css_all (n + css_gain p) q
Proof
  simp[css_all_def,css_path_def,PULL_EXISTS] >> eq_tac >> strip_tac
  >- (conj_tac >> rpt strip_tac
      >- (first_x_assum (qspecl_then [`xs`,`css_short q`] mp_tac) >> simp[])
      >> first_x_assum (qspecl_then [`css_short p`,`xs`] mp_tac) >> simp[])
  >> rpt strip_tac >- simp[] >>
     irule css_safe_mono >> qexists_tac `n + css_gain p` >> simp[css_gain_lower]
QED

Theorem css_all_if:
  css_all n (CSIf ph k v p q) <=>
  css_depth ph <= n /\ css_all n p /\ css_all n q
Proof
  simp[css_all_def,css_path_def] >> eq_tac >> rpt strip_tac >>
  metis_tac[css_short_path,css_safe_def]
QED

Theorem css_need_all:
  !p n. css_need p <= n <=> css_all n p
Proof
  Induct
  >- simp[css_all_def,css_path_def]
  >- simp[css_all_def,css_path_def]
  >- metis_tac[css_check_seq,css_all_seq]
  >> metis_tac[css_check_if,css_all_if]
QED

Theorem css_scope_exact:
  css_need p <= n <=> !xs. css_path p xs ==> css_safe n xs
Proof
  rw[css_need_all,css_all_def]
QED

(* Project the newly reached frame from a successful conversion event. *)
Definition css_frame_def[simp]:
  css_frame (ph,a,chosen,next) = next
End

(* The same burst of successful conversion events accounts for every
   changed history entry, every emitted trace entry, and consumed fuel. *)
Definition css_records_def:
  css_records n st finish <=>
    ?news. finish.cs_path = news ++ st.cs_path /\
           finish.cs_history = MAP css_frame news ++ st.cs_history /\
           finish.cs_fuel + LENGTH news = st.cs_fuel /\
           n <= LENGTH news
End

Theorem css_records_id:
  css_records 0 st st
Proof
  simp[css_records_def] >> qexists_tac `[]` >> simp[]
QED

Theorem css_records_comp:
  css_records n st middle /\ css_records m middle finish ==>
  css_records (n + m) st finish
Proof
  rw[css_records_def] >> qexists_tac `news' ++ news` >>
  gvs[MAP_APPEND,APPEND_ASSOC] >> decide_tac
QED

Theorem css_records_smaller:
  n <= m /\ css_records m st finish ==> css_records n st finish
Proof
  rw[css_records_def] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem css_records_gain:
  css_records n st finish ==> LENGTH st.cs_history + n <= LENGTH finish.cs_history
Proof
  rw[css_records_def] >> simp[] >> decide_tac
QED

Theorem css_at_depth:
  IS_SOME (cs_at ph hs) <=> css_depth ph <= LENGTH hs
Proof
  Cases_on `ph` >> simp[cs_at_def,openImageTheory.oi_fetch_defined] >> decide_tac
QED

Theorem css_step_records:
  cs_step act ph a st = (CSOK,finish) ==> css_records 1 st finish
Proof
  strip_tac >> simp[css_records_def] >> qexists_tac `[HD finish.cs_path]` >>
  gvs[cs_step_def,AllCaseEqs()] >> decide_tac
QED

Theorem css_eval_records:
  !p st finish. cs_eval read act p st = (CSOK,finish) ==>
                css_records (css_gain p) st finish
Proof
  Induct
  >- simp[cs_eval_def,css_records_id]
  >- (simp[cs_eval_def] >> metis_tac[css_step_records])
  >- (rpt gen_tac >> Cases_on `cs_eval read act p st` >>
      rw[cs_eval_def,cs_bind_def] >> gvs[] >> metis_tac[css_records_comp])
  >> rpt gen_tac >> rw[cs_eval_def,cs_branch_def] >>
  gvs[AllCaseEqs()] >> metis_tac[css_records_smaller,MIN_LE,LESS_EQ_REFL]
QED

Theorem css_step_safe:
  css_depth ph <= LENGTH st.cs_history ==> FST (cs_step act ph a st) <> CSNoCut bad
Proof
  strip_tac >> `IS_SOME (cs_at ph st.cs_history)` by simp[css_at_depth] >>
  Cases_on `cs_at ph st.cs_history` >> gvs[cs_step_def] >>
  rw[] >> CASE_TAC >> simp[]
QED

Theorem css_eval_safe:
  !p st. css_need p <= LENGTH st.cs_history ==>
         FST (cs_eval read act p st) <> CSNoCut bad
Proof
  Induct
  >- simp[cs_eval_def]
  >- (simp[cs_eval_def] >> metis_tac[css_step_safe])
  >- (rpt gen_tac >> simp[css_check_seq] >> strip_tac >>
      Cases_on `cs_eval read act p st` >> rw[cs_eval_def,cs_bind_def]
      >- (metis_tac[css_eval_records,css_records_gain,LESS_EQ_TRANS])
      >> metis_tac[FST])
  >> rpt gen_tac >> simp[css_check_if] >> strip_tac >>
  rename1 `css_depth ph <= _` >>
  `IS_SOME (cs_at ph st.cs_history)` by simp[css_at_depth] >>
  Cases_on `cs_at ph st.cs_history` >> gvs[cs_eval_def,cs_condition_def,cs_branch_def] >>
  rw[] >> metis_tac[]
QED

(* Maximum number of primitive attempts on a completed structural path.
   Probing historical predicates consumes no fuel. *)
Definition css_budget_def[simp]:
  css_budget CSId = 0n /\
  css_budget (CSDo ph op) = 1n /\
  css_budget (CSSeq p q) = css_budget p + css_budget q /\
  css_budget (CSIf ph k v p q) = MAX (css_budget p) (css_budget q)
End

Theorem css_step_charge:
  cs_step act ph op st = (CSOK,finish) ==>
  st.cs_fuel = SUC finish.cs_fuel
Proof
  rw[cs_step_def] >> gvs[AllCaseEqs()] >> decide_tac
QED

Theorem css_eval_budget:
  !p st finish. cs_eval read act p st = (CSOK,finish) ==>
                st.cs_fuel <= finish.cs_fuel + css_budget p
Proof
  Induct
  >- simp[cs_eval_def]
  >- (simp[cs_eval_def,ADD1] >> rpt strip_tac >> drule css_step_charge >>
      decide_tac)
  >- (rpt gen_tac >> Cases_on `cs_eval read act p st` >>
      rw[cs_eval_def,cs_bind_def] >> gvs[] >>
      first_x_assum drule >> first_x_assum drule >> decide_tac)
  >> rpt gen_tac >> rw[cs_eval_def,cs_branch_def] >> gvs[AllCaseEqs()] >>
  first_x_assum drule >> simp[MAX_DEF] >> rw[] >> decide_tac
QED

Theorem css_step_sufficient:
  (!now selected op. ?next. act now selected op = INR next) /\
  css_depth ph <= LENGTH st.cs_history /\ 0 < st.cs_fuel ==>
  ?finish. cs_step act ph a st = (CSOK,finish)
Proof
  strip_tac >> `IS_SOME (cs_at ph st.cs_history)` by simp[css_at_depth] >>
  Cases_on `cs_at ph st.cs_history` >> gvs[cs_step_def] >>
  qpat_x_assum `!n s p. _` (qspecl_then [`HD st.cs_history`,`x`,`a`] strip_assume_tac) >>
  gvs[]
QED

Theorem css_eval_sufficient:
  (!now selected op. ?next. act now selected op = INR next) ==>
  !p st. css_need p <= LENGTH st.cs_history /\ css_budget p <= st.cs_fuel ==>
         ?finish. cs_eval read act p st = (CSOK,finish)
Proof
  strip_tac >> Induct
  >- simp[cs_eval_def]
  >- (simp[cs_eval_def] >> rpt strip_tac >> irule css_step_sufficient >>
      simp[] >> decide_tac)
  >- (gen_tac >> simp[css_check_seq] >> strip_tac >>
      `css_budget p <= st.cs_fuel` by decide_tac >>
      `?mid. cs_eval read act p st = (CSOK,mid)` by metis_tac[] >>
      drule css_eval_records >> disch_then (assume_tac o MATCH_MP css_records_gain) >>
      drule css_eval_budget >> strip_tac >>
      `css_need p' <= LENGTH mid.cs_history /\ css_budget p' <= mid.cs_fuel` by decide_tac >>
      simp[cs_eval_def,cs_bind_def] >> metis_tac[])
  >> rpt gen_tac >> simp[css_check_if,MAX_LE] >> strip_tac >>
  rename1 `css_depth ph <= _` >>
  `IS_SOME (cs_at ph st.cs_history)` by simp[css_at_depth] >>
  Cases_on `cs_at ph st.cs_history` >> gvs[cs_eval_def,cs_condition_def,cs_branch_def] >>
  rw[] >> metis_tac[]
QED

(* A longest structural path witnesses sharpness of the budget for the
   branch abstraction. Repeated observations can correlate concrete arms. *)
Definition css_long_def:
  css_long CSId = [] /\
  css_long (CSDo ph op) = [(ph,T)] /\
  css_long (CSSeq p q) = css_long p ++ css_long q /\
  css_long (CSIf ph k v p q) =
    (ph,F)::(if css_budget p <= css_budget q then css_long q else css_long p)
End

Theorem css_long_budget[simp]:
  !p. css_added (css_long p) = css_budget p
Proof
  Induct >> rw[css_long_def,MAX_DEF] >> decide_tac
QED

Theorem css_long_path[simp]:
  !p. css_path p (css_long p)
Proof
  Induct >> rw[css_long_def,css_path_def] >> metis_tac[]
QED

Theorem css_budget_upper:
  !p xs. css_path p xs ==> css_added xs <= css_budget p
Proof
  Induct >> rw[css_path_def] >> gvs[MAX_DEF] >> res_tac >> decide_tac
QED

Theorem css_budget_exact:
  css_budget p <= fuel <=> !xs. css_path p xs ==> css_added xs <= fuel
Proof
  metis_tac[css_budget_upper,css_long_path,css_long_budget,LESS_EQ_TRANS]
QED

(* A guard does not advance the cut. Reading the same field again directly
   inside its true arm must therefore return the same answer. This equality
   also holds on missing cuts, where both sides retain the same fault. *)
Theorem css_repeated_guard:
  cs_eval read act (CSIf ph i v (CSIf ph i v p dead) q) st =
  cs_eval read act (CSIf ph i v p q) st
Proof
  simp[cs_eval_def,cs_branch_def] >> Cases_on `cs_condition read ph i v st` >>
  simp[] >> rw[]
QED

(* An unreachable arm may name an arbitrarily remote cut. The abstract scope
   remains sharp over syntactic paths even though this program succeeds from
   one frame with any primitive interpretation and any fuel. *)
Theorem css_correlated_scope_gap:
  let p = CSIf CSNow i v (CSIf CSNow i v CSId (CSDo (CSPast k) a)) CSId in
    css_need p = SUC (SUC k) /\
    (!st. 0 < LENGTH st.cs_history ==> cs_eval read act p st = (CSOK,st))
Proof
  simp[LET_THM,css_repeated_guard] >> conj_tac
  >- (simp[MAX_DEF] >> decide_tac)
  >> rpt strip_tac >> `IS_SOME (cs_at CSNow st.cs_history)` by
       (simp[css_at_depth] >> decide_tac) >>
     Cases_on `cs_at CSNow st.cs_history` >> gvs[cs_eval_def,cs_branch_def,cs_condition_def]
QED
