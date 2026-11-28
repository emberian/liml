(*
  The host program: any declaration list P that binds a turn function, an
  initial state and a list of boot messages (under the names tn, inn, bn),
  followed by the journaling shim of vatProg and an event loop that feeds
  each input record to the turn function and emits what it returns.

    fun emits xs = case xs of [] => () | x::r => (#(emit) x nil; emits r)
    fun loop st = (input ();
                   case turn st (CopyAw8Str buf 0 64) of
                     (st2, outs) => (emits outs; loop st2))
    val () = (emits boot; loop init)

  Only the syntax is here; what the program does is in vatHostTheory.
*)
Theory vatHostProg
Ancestors
  ast vatProg
Libs
  preamble

Overload V[local] = “λx. Var (Short x)”
Overload N[local] = “λi. Lit (IntLit i)”
Overload Seq[local] = “λe1 e2. Let NONE e1 e2”
Overload Call[local] = “λf x. App Opapp [f; x]”

Definition emits_body_def:
  emits_body =
    Mat (V «xs»)
      [(Pcon (SOME (Short «[]»)) [], Con NONE []);
       (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «r»],
        Seq (App (FFI «emit») [V «x»; V «nil»]) (Call (V «emits») (V «r»)))]
End

Definition hloop_body_def:
  hloop_body tn =
    Seq (Call (V «input») (Con NONE []))
      (Mat (Call (Call (V tn) (V «st»))
                 (App CopyAw8Str [V «buf»; N 0; N 64]))
         [(Pcon NONE [Pvar «st2»; Pvar «outs»],
           Seq (Call (V «emits») (V «outs»)) (Call (V «loop») (V «st2»)))])
End

Definition host_decs_def:
  host_decs tn inn bn =
    [Dletrec unknown_loc [(«emits», «xs», emits_body)];
     Dletrec unknown_loc [(«loop», «st», hloop_body tn)];
     Dlet unknown_loc (Pcon NONE [])
       (Seq (Call (V «emits») (V bn)) (Call (V «loop») (V inn)))]
End

Definition host_prog_def:
  host_prog P tn inn bn = P ++ shim_decs ++ host_decs tn inn bn
End

(* the names the shim and the host bind; P's three names must differ *)
Definition host_names_def:
  host_names = [«buf»; «nil»; «input»; «emits»; «loop»; «st»]
End

