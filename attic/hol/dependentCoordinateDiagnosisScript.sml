Theory dependentCoordinateDiagnosis
Ancestors
  dependentCoordinate dependentCoordinateAuthority dependentCoordinateFiber
  dependentFrame dependentFrameStatus dependentFrameDemand dependentFrameHandoff
  dependentFrameWarrant list rich_list arithmetic pred_set

(* Restrict here to a pinned structurally valid issued frame. Rechecking
   that frame may inspect its key tape and callback source, but consults no
   facts when deciding how many replies the observations identify. *)
Theorem dc_measurement_outcomes:
  ~NULL channels /\ dc_chart_ok domain channels obs /\
  df_prepare 3 n tape mode sel old fresh ds ss vs start pre post l r w B = [1] ==>
  let ctx = dc_context n tape mode sel vs history ;
      candidates = dc_candidates ctx domain channels obs ;
      run = dc_serve 1 image scope domain channels history obs fs n tape mode sel old fresh ds ss vs start pre post l r w B ;
      needed = df_missing fs (dc_observation_facts image obs)
  in (candidates = [] ==> run = if NULL needed then [12] else df_facts_report needed) /\
     (!a b rest. candidates = a::b::rest ==>
        run = if NULL needed then dc_ambiguous candidates (dc_discriminators ctx candidates channels obs)
              else df_facts_report needed)
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  fs[dc_chart_ok_def] >>
  simp[dc_serve_def,dc_chart_ok_def,LET_THM] >>
  conj_tac >> rpt strip_tac >> fs[dc_answer_def,LET_THM]
QED

(* No pattern of live old warrants, old replies, or revocations can choose
   among two distinct archived candidates for the receiver. If two cuts
   disagree on all such facts and agree on the modern footprint, even the
   order of suggestions and the exact unmet-measurement report are equal. *)
Theorem dc_ambiguous_cut_locality:
  ~NULL channels /\ dc_chart_ok domain channels obs /\
  df_prepare 3 n tape mode sel old fresh ds ss vs start pre post l r w B = [1] /\
  dc_candidates (dc_context n tape mode sel vs history) domain channels obs = x::y::rest /\
  (!fact. MEM fact (dc_observation_facts image obs) ==> (MEM fact fs <=> MEM fact gs)) ==>
  dc_serve 1 image scope domain channels history obs fs n tape mode sel old fresh ds ss vs start pre post l r w B =
  dc_serve 1 image scope domain channels history obs gs n tape mode sel old fresh ds ss vs start pre post l r w B
Proof
  strip_tac >>
  `df_missing fs (dc_observation_facts image obs) = df_missing gs (dc_observation_facts image obs)`
    by (simp[df_missing_def,FILTER_EQ,MEM_nub]) >>
  fs[dc_chart_ok_def] >> simp[dc_serve_def,dc_chart_ok_def,dc_answer_def,LET_THM]
QED

(* Conversely, on an empty or ambiguous inverse fiber, source evidence for
   the indicated modern observations suffices to expose the entire residual. *)
Theorem dc_ambiguous_repair_iff:
  ~NULL channels /\ dc_chart_ok domain channels obs /\
  df_prepare 3 n tape mode sel old fresh ds ss vs start pre post l r w B = [1] /\
  dc_candidates (dc_context n tape mode sel vs history) domain channels obs = x::y::rest ==>
  (dc_serve 1 image scope domain channels history obs (batch ++ fs) n tape mode sel old fresh ds ss vs start pre post l r w B =
     dc_ambiguous (x::y::rest) (dc_discriminators (dc_context n tape mode sel vs history) (x::y::rest) channels obs) <=>
    set (df_missing fs (dc_observation_facts image obs)) SUBSET set batch)
Proof
  strip_tac >> fs[dc_chart_ok_def] >>
  simp[dc_serve_def,dc_chart_ok_def,dc_answer_def,LET_THM,NULL_EQ,df_missing_least] >>
  rw[] >> simp[dc_ambiguous_def,df_facts_report_def]
QED
