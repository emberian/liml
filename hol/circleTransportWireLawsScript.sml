Theory circleTransportWireLaws
Ancestors circleTransportWire circleTransportCodec list option pair arithmetic

(* One law covers both reading a value from any suffix and uniqueness of its
   representation in a received stream. Products preserve both directions. *)
Definition ctw_codec_def:
  ctw_codec get put <=>
    !xs value rest. get xs = SOME (value,rest) <=> xs = put value ++ rest
End

Theorem ctw_codec_int:
  ctw_codec ct_get_int ct_put_int
Proof simp[ctw_codec_def,ct_get_int_exact]
QED

Theorem ctw_codec_path:
  ctw_codec ct_get_path ct_put_path
Proof simp[ctw_codec_def,ct_get_path_exact]
QED

Theorem ctw_codec_num:
  ctw_codec ctw_num ctw_put_num
Proof
  rw[ctw_codec_def] >> Cases_on `xs` >> simp[ctw_num_def,ctw_put_num_def]
QED

Theorem ctw_codec_law:
  ctw_codec ctw_law ctw_put_law
Proof
  rw[ctw_codec_def] >> Cases_on `xs` >> Cases_on `value` >>
  rw[ctw_law_def,ctw_put_law_def] >> gvs[]
QED

Theorem ctw_codec_nums:
  ctw_codec ctw_nums ctw_put_nums
Proof
  rw[ctw_codec_def] >> Cases_on `xs` >> simp[ctw_nums_def,ctw_put_nums_def] >>
  eq_tac >> strip_tac >> gvs[TAKE_DROP,TAKE_APPEND1,DROP_APPEND2]
QED

Theorem ctw_pair_some:
  ctw_pair p q xs = SOME ((x,y),rest) <=>
    ?middle. p xs = SOME (x,middle) /\ q middle = SOME (y,rest)
Proof
  simp[ctw_pair_def] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED

Theorem ctw_codec_pair:
  ctw_codec p f /\ ctw_codec q g ==>
  ctw_codec (ctw_pair p q) (ctw_cat f g)
Proof
  rw[ctw_codec_def] >> Cases_on `value` >> simp[ctw_pair_some,ctw_cat_def] >>
  metis_tac[APPEND_ASSOC]
QED

val both = fn a => fn b => MATCH_MP ctw_codec_pair (CONJ a b);
val law = ctw_codec_law;
val signed = ctw_codec_int;
val path = ctw_codec_path;
val num = ctw_codec_num;

Theorem ctw_codec_frame:
  ctw_codec ctw_get_frame ctw_put_frame
Proof
  rw[ctw_codec_def,ctw_get_frame_def,ctw_put_frame_def] >>
  metis_tac[REWRITE_RULE[ctw_codec_def] (both law (both signed (both path (both num path))))]
QED

Theorem ctw_finish_some:
  ctw_finish make get xs = SOME request <=>
    ?x. get xs = SOME (x,[]) /\ request = make x
Proof
  simp[ctw_finish_def] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[NULL_EQ]
QED

Theorem ctw_finished_codec:
  ctw_codec get put ==>
  (ctw_finish make get xs = SOME request <=>
     ?x. xs = put x /\ request = make x)
Proof simp[ctw_codec_def,ctw_finish_some]
QED

val frame = ctw_codec_frame;
val requests =
  [path, both path path, both law (both signed path),
   both law (both signed (both path num)), both frame num,
   both frame (both law (both num ctw_codec_nums)), both frame (both law num),
   both frame (both law path), frame];
val finished = map (MATCH_MP ctw_finished_codec) requests;

Theorem ctw_parse_encode[simp]:
  ctw_parse (ctw_encode request) = SOME request
Proof
  Cases_on `request` >> simp([ctw_encode_def,ctw_parse_def,ctw_read_def] @ finished)
QED

Theorem ctw_read_canonical:
  ctw_read tag xs = SOME request ==> ctw_encode request = [41;1;tag] ++ xs
Proof
  rw[ctw_read_def] >> fs finished >> gvs[ctw_encode_def]
QED

Theorem ctw_parse_exact:
  ctw_parse bytes = SOME request <=> bytes = ctw_encode request
Proof
  reverse eq_tac >- (rw[] >> simp[]) >>
  Cases_on `bytes` >> simp[ctw_parse_def] >>
  Cases_on `t` >> simp[ctw_parse_def] >>
  Cases_on `t'` >> simp[ctw_parse_def] >>
  strip_tac >> drule ctw_read_canonical >> simp[]
QED

Theorem ctw_encode_injective[simp]:
  ctw_encode r = ctw_encode s <=> r = s
Proof metis_tac[ctw_parse_encode,optionTheory.SOME_11]
QED

Theorem ctw_wire_encoded[simp]:
  ct_wire (ctw_encode request) = ctw_run request
Proof
  `ctw_encode request <> [41;1]` by (Cases_on `request` >> simp[ctw_encode_def]) >>
  simp[ct_wire_def]
QED

Theorem ctw_valid_result:
  !request. ctw_run request = [0] \/ ?payload. ctw_run request = 1::payload
Proof
  ho_match_mp_tac ct_request_induction >>
  simp[FORALL_PROD,ctw_run_def,ctw_result_frame_def,ctw_claim_def] >>
  rpt conj_tac >> rpt gen_tac >> BasicProvers.every_case_tac >> simp[]
QED

Theorem ctw_malformed_exact:
  ct_wire xs = [2] <=> xs <> [41;1] /\ !request. xs <> ctw_encode request
Proof
  Cases_on `xs = [41;1]` >> simp[] >>
  Cases_on `ctw_parse xs` >> simp[ct_wire_def,GSYM ctw_parse_exact] >>
  qspec_then `x` strip_assume_tac ctw_valid_result >> simp[]
QED

Theorem ctw_put_frame_injective[simp]:
  ctw_put_frame f = ctw_put_frame g <=> f = g
Proof
  reverse eq_tac >- simp[] >> strip_tac >>
  `ctw_get_frame (ctw_put_frame f) = SOME (f,[]) /\
   ctw_get_frame (ctw_put_frame g) = SOME (g,[])` by
     simp[REWRITE_RULE[ctw_codec_def] ctw_codec_frame] >>
  gvs[]
QED

Theorem ctw_frame_reply_exact:
  ctw_result_frame answer = 1::ctw_put_frame f <=> answer = SOME f
Proof Cases_on `answer` >> simp[ctw_result_frame_def]
QED

(* The intermediate cut may cross the original/grown boundary. A caller
   holding the successful bytes can resume in a third family using the full
   intermediate frame, obtaining the same encoded trace as a direct reclock. *)
Theorem ctw_wire_reclock_composes:
  ct_wire (ctw_encode (CTWReclock ((law,input,path,k,trace),middle,e))) =
    1::ctw_put_frame mid ==>
  ct_wire (ctw_encode (CTWReclock (mid,receiving,f))) =
  ct_wire (ctw_encode (CTWReclock ((law,input,path,k,trace),receiving,e ++ f)))
Proof
  simp[ctw_run_def,ctw_frame_reply_exact] >>
  metis_tac[circleTransportCutTheory.ct_reclock_composes]
QED

(* The same old-to-grown change can reverse an intermediate observation while
   preserving the endpoint. A caller supplies the precise cuts to inspect. *)
Theorem ctw_wire_claim_losses:
  ct_wire (ctw_encode (CTWClaim ((F,z,p,k,tr),T,m,cuts))) =
    if ct_verify (F,z,p,k,tr) /\ EVERY (\i. i <= k) cuts then
      1::ctw_put_nums
        (FILTER (\i. if m = 0 then ct_degree (TAKE i p) <> CPos 0
                     else (2 * ct_magnitude (ct_degree (TAKE i p))) MOD m <> 0) cuts)
    else [0]
Proof simp[ctw_run_def,ctw_claim_def,circleTransportClaimTheory.ct_claim_losses_opposite]
QED
