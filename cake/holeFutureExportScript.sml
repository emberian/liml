Theory holeFutureExport
Ancestors
  holeFutureWire holeFutureWords holeFutureCertificate holeFutureUniformExample
  replyProtocol residentCalculus list

(* The first, still-open coordinate selects a continuation. The second
   coordinate is the held proof number 11 at ground address (4,8). *)
Definition hfx_source_def:
  hfx_source =
    RPRead RNat (RPRead (RGround (RLit 4) (RLit 8))
      (RPIf (RVar 1) (RLit 0) (RPReturn RNat (RLit 3)) (RPReturn RNat (RLit 9))))
End

val noBranches = ``[]:num list``;
val paid = ``[(4n,8n,11n)]``;
fun source base = {arity=1,context= ``[]:rc_ty list``,values= ``[]:num list``,
                   protocol= ``hfx_source``,slots= ``[RVar 0;RLit 11]``,base=base};
fun distinguish base =
  case holeFutureExportLib.FUTURE (source base) {branches=noBranches} of
    holeFutureExportLib.Distinguished result => result
  | _ => raise Fail "expected the solver to export a distinguishing certificate";

val original = distinguish ``[]:(num#num#num) list``;
val originalCert = #certificate original;
val _ = if aconv (#gift original) paid then ()
        else raise Fail "unexpected distinguishing donation";
val _ = save_thm ("hfx_archived_source",#archive_eq originalCert);
val _ = save_thm ("hfx_original_checked",#accepted originalCert);
val _ = save_thm ("hfx_least_gift",#least original);

(* A receipt claiming the formerly missing donation as least must be refused
   by a receiver that already admits it. Carry precisely the same archive. *)
val carried = #archive originalCert;
val oldClaim = EVAL ``hfw_wire (hfw_packet ^paid ^carried)``;
val _ = if aconv (rhs (concl oldClaim)) ``[0n]``
        then ignore (save_thm ("hfx_old_claim_refused",oldClaim))
        else raise Fail "receiver accepted a stale least-donation claim";

val refreshed = distinguish paid;
val _ = if aconv (#gift refreshed) ``[]:(num#num#num) list`` then ()
        else raise Fail "new cut did not discharge the whole distinguishing gift";
val _ = save_thm ("hfx_refreshed_checked", #accepted (#certificate refreshed));
val _ = save_thm ("hfx_refreshed_least", #least refreshed);

(* A finite universal certificate over all naturals. Branch 7 is justified
   by the earlier comparison. The packet carries the still-unpaid ground
   proposition along with the event it will release. *)
val positiveSource = {arity=1,context= ``[]:rc_ty list``,values= ``[]:num list``,
                      protocol= ``hfe_protocol``,slots= ``[RVar 0]``,base= ``[(6n,1n,2n)]``};
val _ = case holeFutureExportLib.POSITIVE positiveSource {seed= ``[0n]``,branches= ``[7n]``} of
    NONE => raise Fail "expected the checked uniform residue"
  | SOME good => (ignore (save_thm ("hfx_positive_source",#archive_eq good));
                  ignore (save_thm ("hfx_positive_checked",#accepted good)));
