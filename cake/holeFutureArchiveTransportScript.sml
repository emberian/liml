Theory holeFutureArchiveTransport
Ancestors holeFutureRecut holeFutureWords holeFutureWire holeFutureCertificate
  list pair option

Definition hfr_wrap_def:
  hfr_wrap f HFRRejected = HFRRejected /\
  hfr_wrap f HFRJoined = HFRJoined /\
  hfr_wrap f (HFRProof next) = HFRProof (f next)
End

Definition hfr_archive_def:
  hfr_archive base original =
    case hfw_decode original of NONE => HFRRejected
    | SOME(k,n,G,vs,p,slots,proof) =>
        if k <> 0 then HFRRejected else
          hfr_wrap (hfw_archive 0 n G vs p slots) (hfr_check n G vs p slots base proof)
End

Theorem hfr_archive_canonical:
  hfr_archive base (hfw_archive k n G vs p slots proof) =
    if k <> 0 then HFRRejected else
      hfr_wrap (hfw_archive 0 n G vs p slots) (hfr_check n G vs p slots base proof)
Proof
  `hfw_decode (hfw_archive k n G vs p slots proof) = SOME(k,n,G,vs,p,slots,proof)`
    by simp[hfw_decode_exact] >> simp[hfr_archive_def]
QED

Triviality hfr_wrapped:
  hfr_wrap f r = HFRProof q <=> ?next. r = HFRProof next /\ q = f next
Proof Cases_on `r` >> simp[hfr_wrap_def] >> metis_tac[]
QED

Theorem hfr_archive_emits:
  hfr_archive base original = HFRProof next <=>
    ?n G vs p slots proof q.
      original=hfw_archive 0 n G vs p slots proof /\
      hfr_check n G vs p slots base proof=HFRProof q /\
      next=hfw_archive 0 n G vs p slots q
Proof
  reverse eq_tac >- (strip_tac >> gvs[hfr_archive_canonical,hfr_wrap_def]) >>
  simp[hfr_archive_def,AllCaseEqs(),hfr_wrapped] >> strip_tac >> gvs[hfw_decode_exact] >> metis_tac[]
QED

Theorem hfr_archive_sound:
  hfr_archive base original = HFRProof next ==> hfw_wire (hfw_packet base next) = [1]
Proof
  simp[hfr_archive_emits,hfr_check_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  metis_tac[hfr_make_gate]
QED

Theorem hfr_archive_compose:
  hfr_archive mid original = HFRProof at_mid ==>
  hfr_archive final at_mid = hfr_archive final original
Proof simp[hfr_archive_emits] >> strip_tac >> gvs[hfr_archive_canonical] >> metis_tac[hfr_move_twice]
QED
