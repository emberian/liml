Theory holeFutureAutomaticExport
Ancestors holeForecastPruning holeFutureWire holeFutureWords holeProtocol
          replyProtocol residentCalculus list

(* These archives are actual term-and-proof words, validated by hfw_wire.
   The sender knows the archived source and current cut. It supplies neither
   a branch address nor the theory behind the affine comparison. *)
val x = ``RVar 0``;
fun source a b = {
  arity=1, context= ``[]:rc_ty list``,values= ``[]:num list``,
  protocol= ``RPRead RNat (RPIf ^a ^b (RPReturn RNat (RLit 99)) (RPReturn RNat (RLit 7)))``,
  slots= ``[RVar 0]``, base= ``[]:(num#num#num) list``};
val shifted = source ``RAdd ^x (RLit 1)`` x;
val doubled = source ``RAdd ^x ^x`` ``RLit 1``;
val seven = ``1::hfw_descriptor (SOME (RPOResult NONE 7,[]))``;
fun save_checked name cert =
  let val expected = rhs (concl (EVAL seven))
  in if aconv (#response (cert:holeFutureExportLib.export)) expected then
       ignore (save_thm (name,#accepted cert))
     else raise Fail (name ^ ": expected an open numerical result 7") end;
val _ = case holeFutureExportLib.POSITIVE_AUTO shifted of
    SOME cert => save_checked "hfx_auto_shift_checked" cert
  | NONE => raise Fail "automatic export of x+1 = x was refused";
val _ = case holeFutureExportLib.FUTURE_AUTO doubled of
    holeFutureExportLib.Stable {certificate=SOME cert,...} =>
      save_checked "hfx_auto_parity_checked" cert
  | _ => raise Fail "automatic classification of 2*x = 1 did not export a uniformity certificate";
