Theory dependentFlightChain
Ancestors
  dependentFrameExecution dependentFrameService dependentFrameWarrant dependentFrameKey
  dependentFrameHandoff dependentFrameCapture list

Triviality dfc_capture_words:
  df_serve 0 n [] q j old fresh ds ss fs vs s pre post l r w a B = 5::body <=>
  ?prefix. df_run 0 n [] q j old fresh ds ss fs vs s pre post l r w a B = 5::prefix /\
    body = df_frame n prefix q j old fresh ds ss vs s pre post l r w a B
Proof
  Cases_on `df_run 0 n [] q j old fresh ds ss fs vs s pre post l r w a B` >>
  simp[df_serve_def] >> Cases_on `h = 5` >> simp[] >> metis_tac[]
QED

Triviality dfc_issue_words:
  df_serve 2 n prefix m i old fresh ds ss fs vs s pre post l r w a B = 7::sent <=>
  ?offer. df_run 2 n prefix m i old fresh ds ss fs vs s pre post l r w a B = 7::offer /\
    sent = df_frame n (prefix ++ offer) m i old fresh ds ss vs s pre post l r w 0 B
Proof
  Cases_on `df_run 2 n prefix m i old fresh ds ss fs vs s pre post l r w a B` >>
  simp[df_serve_def] >> Cases_on `h = 7` >> simp[] >> metis_tac[]
QED

(* A body actually returned at the first vat contains exactly the common
   prefix of the two normalization traces up to this cut. *)
Theorem dfc_capture_origin:
  q <= 2 /\
  AppReturns (LIST_TYPE NUM (28::df_capture_packet n q j old fresh ds ss fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM (5::body)) ==>
  df_prefix n l = df_prefix n r /\
  body = df_frame n (df_prefix n l) q j old fresh ds ss vs s pre post l r w a B
Proof
  strip_tac >>
  `df_serve 0 n [] q j old fresh ds ss fs vs s pre post l r w a B = 5::body`
    by metis_tac[translated_df_capture] >>
  fs[dfc_capture_words,df_capture_exact,df_cut_def] >> metis_tac[]
QED

(* Issuing chooses its callback in the extended family. Only a generated
   send-time offer enters the suspended image. Its reply slot is still zero. *)
Theorem dfc_issue_origin:
  q <= 2 /\ m <= 2 /\
  AppReturns (LIST_TYPE NUM (29::df_issue_growth_packet m i more rows rim gs
    (df_frame n prefix q j old fresh ds ss vs s pre post l r w a B)))
    vat_wire_v (LIST_TYPE NUM (7::sent)) ==>
  ?row. df_lookup m i old (ds ++ rows) = SOME row /\
    df_run 2 n prefix m i old (fresh ++ more) (ds ++ rows) (ss ++ rim) gs
      vs s pre post l r w a B = 7::df_offer vs s pre post l w row /\
    sent = df_frame n (prefix ++ df_offer vs s pre post l w row) m i old
      (fresh ++ more) (ds ++ rows) (ss ++ rim) vs s pre post l r w 0 B
Proof
  strip_tac >>
  `df_serve 2 n prefix m i old (fresh ++ more) (ds ++ rows) (ss ++ rim)
    gs vs s pre post l r w a B = 7::sent` by metis_tac[translated_df_grow_issue] >>
  fs[dfc_issue_words] >> drule (iffLR df_issue_iff) >> strip_tac >> gvs[] >> metis_tac[]
QED

(* Every destination can use the two returned word lists verbatim. Only
   the return cut and the actual reply come from the third invocation. *)
Theorem translated_df_flight_chain:
  q <= 2 /\ m <= 2 /\
  AppReturns (LIST_TYPE NUM (28::df_capture_packet n q j old fresh ds ss fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM (5::body)) /\
  AppReturns (LIST_TYPE NUM (29::df_issue_growth_packet m i more rows rim gs body))
    vat_wire_v (LIST_TYPE NUM (7::sent)) ==>
  ?row. df_lookup m i old (ds ++ rows) = SOME row /\
    !actual live words.
      let answer = df_run 3 n (df_prefix n l ++ df_offer vs s pre post l w row) m i old
            (fresh ++ more) (ds ++ rows) (ss ++ rim) live vs s pre post l r w actual B ;
          missing = df_missing live (df_required 3 m i old (fresh ++ more) (ds ++ rows)
            (ss ++ rim) vs s pre post l r w actual B)
      in (AppReturns (LIST_TYPE NUM (29::df_return_packet actual live sent)) vat_wire_v (LIST_TYPE NUM words) <=>
          answer = words) /\
         answer = if NULL missing then df_value vs s pre post l w actual row else df_facts_report missing
Proof
  strip_tac >> drule_all dfc_capture_origin >> strip_tac >> gvs[] >>
  drule_all dfc_issue_origin >> strip_tac >> gvs[] >>
  rpt gen_tac >> conj_tac
  >- (irule translated_df_return >> simp[df_prefix_length,df_offer_def]) >>
  drule df_issue_return >> simp[LET_THM] >> metis_tac[]
QED
