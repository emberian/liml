Theory holeFuturePositiveTransport
Ancestors
  holeFutureEntryTransport holeFutureUniformTransport holeFutureCuts holeFutureWire
  holeFutureWords holeFutureCertificate holeProtocol holeDonation framedFuture
  dependentFrameDemand fieldRegraftFlight fieldRegraftService calculusWire
  holeFutureExecution framedFutureExecution requestTransport replyProtocolWords
  list pred_set

Triviality hft_descriptor_nonempty:
  !d. hfw_descriptor d <> []
Proof Cases >> simp[hfw_descriptor_def] >> PairCases_on `x` >> simp[hfw_descriptor_def]
QED

Triviality hft_negative:
  hfw_neg_check n G vs p slots base proof <> 1 :: hfw_descriptor d
Proof simp[hfw_neg_check_def,AllCaseEqs(),hft_descriptor_nonempty]
QED

Triviality hft_positive:
  hfw_serve kind n G vs p slots base proof = 1 :: hfw_descriptor d <=>
  kind = 1 /\ hfc_enter n G vs p slots base /\
  hfu_check n G (MAP RLit vs) p slots base proof /\
  hd_residue base (hfc_view G vs p slots (TAKE n proof)) = d
Proof
  Cases_on `kind = 1` >- simp[GSYM hfw_packet_decodes,hfw_positive_packet] >>
  Cases_on `kind = 0` >> gvs[hfw_serve_def,hft_negative] >> rw[] >> simp[hft_negative]
QED

(* Retain the byte string, including the seed and every branch selection.
   The recipient may reorder or duplicate facts when extending its cut. *)
Theorem hfw_serve_larger:
  set base SUBSET set fresh /\
  hfw_serve kind n G vs p slots base proof = 1 :: hfw_descriptor d ==>
  hfw_serve kind n G vs p slots fresh proof = 1 :: hfw_descriptor (hd_residue fresh d)
Proof
  simp[hft_positive] >> strip_tac >>
  `set (fresh ++ base) = set fresh` by (fs[EXTENSION,SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  `hfc_enter n G vs p slots fresh` by metis_tac[hfc_enter_recheck,SUBSET_TRANS] >>
  metis_tac[hfu_check_larger,hd_residue_compose,hd_residue_extensional]
QED

(* A recipient may also revoke facts. The identical accepted certificate
   works there exactly when the actual lexical commitments are still funded
   and every previously checked leaf has the new seed's residual descriptor. *)
Theorem hfw_positive_recut:
  hfw_serve k n G vs p slots base proof = 1 :: hfw_descriptor old ==>
  (hfw_serve k n G vs p slots now proof = 1 :: hfw_descriptor fresh <=>
   set (df_context_facts G ++ hfc_local_facts G vs) SUBSET set now /\
   fresh = hd_residue now (hfc_view G vs p slots (TAKE n proof)) /\
   EVERY (λd. hd_residue now d = fresh)
     (hfu_leaves (DROP n proof) 1 [] (hp_compile G (MAP RLit vs) p slots)))
Proof
  simp[hft_positive] >> strip_tac >> gvs[] >>
  drule hfc_enter_recheck >> drule hfu_check_recut >>
  simp[LET_THM,hfc_view_compiled] >> metis_tac[]
QED

Triviality hft_grow:
  hfw_serve kind n G vs p slots base proof = 1 :: hfw_descriptor d ==>
  hfw_serve kind n G vs p slots (gift ++ base) proof = 1 :: hfw_descriptor (hd_residue gift d)
Proof simp[hft_positive,hd_residue_compose] >> metis_tac[hfu_check_grow,hfc_enter_grow]
QED

Triviality hft_wire_at:
  hfw_wire (hfw_packet receiptFacts archive) =
  case hfw_decode archive of NONE => [2] | SOME (k,n,G,vs,p,slots,proof) =>
     hfw_serve k n G vs p slots receiptFacts proof
Proof simp[hfw_packet_def,hfw_wire_def]
QED

Theorem hfw_positive_archive_larger:
  set base SUBSET set fresh /\ hfw_wire (hfw_packet base archive) = 1 :: hfw_descriptor d ==>
  hfw_wire (hfw_packet fresh archive) = 1 :: hfw_descriptor (hd_residue fresh d)
Proof
  rewrite_tac[hft_wire_at] >> Cases_on `hfw_decode archive` >> simp[] >>
  PairCases_on `x` >> simp[] >> metis_tac[hfw_serve_larger]
QED

Theorem hfw_positive_archive_grow:
  hfw_wire (hfw_packet base archive) = 1 :: hfw_descriptor d ==>
  hfw_wire (hfw_packet (gift ++ base) archive) = 1 :: hfw_descriptor (hd_residue gift d)
Proof
  rewrite_tac[hft_wire_at] >> Cases_on `hfw_decode archive` >> simp[] >>
  PairCases_on `x` >> simp[] >> metis_tac[hft_grow]
QED

(* A successful framed forecast has already funded the originating flight
   and replayed the frozen field prefix. Extending a cut preserves both. *)
Triviality hft_frame_at:
  ff_wire (hfw_packet receiptFacts archive) =
  case ff_read archive of NONE => [2] | SOME (k,n,slots,proof,a,past,p,flight) =>
     ff_serve receiptFacts k n slots proof a past p flight
Proof simp[hfw_packet_def,ff_wire_def]
QED

Theorem ff_positive_archive_grow:
  ff_wire (hfw_packet base archive) = 1 :: hfw_descriptor d ==>
  ff_wire (hfw_packet (gift ++ base) archive) = 1 :: hfw_descriptor (hd_residue gift d)
Proof
  rewrite_tac[hft_frame_at] >> Cases_on `ff_read archive` >> simp[] >>
  PairCases_on `x` >> simp[ff_serve_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[NULL_EQ,df_missing_empty] >>
  fs[SUBSET_DEF] >> metis_tac[hft_grow,MEM_APPEND]
QED

Theorem ff_positive_archive_larger:
  set base SUBSET set fresh /\ ff_wire (hfw_packet base archive) = 1 :: hfw_descriptor d ==>
  ff_wire (hfw_packet fresh archive) = 1 :: hfw_descriptor (hd_residue fresh d)
Proof
  rewrite_tac[hft_frame_at] >> Cases_on `ff_read archive` >> simp[] >>
  PairCases_on `x` >> simp[ff_serve_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[NULL_EQ,df_missing_empty] >>
  metis_tac[SUBSET_TRANS,hfw_serve_larger]
QED

(* Even on replacement, success establishes that the old frame reached an
   open read. The flight's historical funding must survive alongside the
   exact lexical and checked-leaf conditions of the ordinary certificate. *)
Theorem ff_positive_recut:
  frg_flight flight a = SOME (G,env,origin,r,need) /\
  ff_serve base k n slots proof a past p flight = 1 :: hfw_descriptor old ==>
  (ff_serve now k n slots proof a past p flight = 1 :: hfw_descriptor fresh <=>
    let held = MAP RLit past ++ slots in
      set need SUBSET set now /\
      set (df_context_facts G ++ hfc_local_facts G env) SUBSET set now /\
      fresh = hd_residue now (hfc_view G env p held (TAKE n proof)) /\
      EVERY (λd. hd_residue now d = fresh)
        (hfu_leaves (DROP n proof) 1 [] (hp_compile G (MAP RLit env) p held)))
Proof
  strip_tac >> Cases_on `set need SUBSET set base` >>
  gvs[ff_serve_def,LET_THM,NULL_EQ,df_missing_empty] >>
  Cases_on `frg_path env p past` >> gvs[] >> PairCases_on `x` >> Cases_on `x0` >> gvs[] >>
  Cases_on `set need SUBSET set now` >> simp[] >>
  drule hfw_positive_recut >> simp[LET_THM]
QED

Theorem translated_hfw_archive_grow =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_positive_archive_grow

Theorem translated_hfw_archive_larger =
  REWRITE_RULE [GSYM translated_hfw_words] hfw_positive_archive_larger

Theorem translated_ff_archive_grow =
  REWRITE_RULE [GSYM translated_ff_words] ff_positive_archive_grow

Theorem translated_ff_archive_larger =
  REWRITE_RULE [GSYM translated_ff_words] ff_positive_archive_larger

Theorem translated_hfw_positive_recut =
  REWRITE_RULE [GSYM hfw_packet_decodes] hfw_positive_recut
  |> REWRITE_RULE [GSYM translated_hfw_words]

Theorem translated_ff_positive_recut =
  REWRITE_RULE [GSYM (UNDISCH ff_packet_decodes)] ff_positive_recut
  |> REWRITE_RULE [GSYM translated_ff_words] |> DISCH_ALL
