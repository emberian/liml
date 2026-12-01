-- The residents of the living display (deep/hol/living, deep/hol/upgrade) as Res programs,
-- after design/LANGUAGE.md section 9.  A picture is a line of text here.

datatype event = Press of {x : int, y : int} | Key of int
datatype action = Add | Reset
datatype verdict = No | Yes | ..

interface Surface = { update : str -> unit latest }
interface View = { attach : ref Surface -> unit ; event : event -> unit }
interface Sink = { value : int -> unit ; prop n : int ; prop label : str }
interface Keeper = { may : action -> verdict }
interface Ticked = { tick : int -> unit latest }
interface Gate = { effect : str -> unit }
interface GateCtl = { enact : unit -> int ; drop : unit -> int ; query waiting : unit -> int }

-- a surface that draws on a port: stands where the compositor will
object board (out : ref Port) : Surface = {
  on update s via who = tell out.cmd("  [surface " ^ Int.toString who ^ "] " ^ s ^ "\n")
}

object keeper () : Keeper = { on may a = Yes }

object counter (label : str, keeper : ref Keeper) : View + Sink = {
  state n : int = 0
  state note : str = ""
  state surf : (ref Surface) option = None
  fun show () = case surf of
      Some s => tell s.update(label ^ "  n = " ^ Int.toString n ^ note)
    | None => ()
  on attach s = (surf := Some s; show ())
  on value v = (n := n + v; show ())
  on event ev = case ev of
      Press p =>
        if note = "  asking keeper" then () else
        let a = if p.x < 8 then Add else Reset in
          (note := "  asking keeper"; show ();
           (case ask keeper.may(a) of
              Yes => (n := (case a of Add => n + 1 | Reset => 0); note := "")
            | No  => note := "  refused");
           show ())
    | _ => ()
}

object clock () : View + Ticked = {
  state t : int = 0
  state surf : (ref Surface) option = None
  fun show () = case surf of Some s => tell s.update("clock " ^ Int.toString t) | None => ()
  on attach s = (surf := Some s; show ())
  on event ev = ()
  on tick n = (t := n; show ())
}

object feed (target : ref Sink, step : int) : Ticked = {
  on tick n = tell target.value(step)
}

object teller (amount : int, gate : ref Gate) : View = {
  state sent : int = 0
  state surf : (ref Surface) option = None
  fun show () = case surf of
      Some s => tell s.update("[ pay " ^ Int.toString amount ^ " ]  sent " ^ Int.toString sent)
    | None => ()
  on attach s = (surf := Some s; show ())
  on event ev = case ev of
      Press p => (sent := sent + 1;
                  tell gate.effect("pay " ^ Int.toString amount ^ " #" ^ Int.toString sent);
                  show ())
    | _ => ()
}

-- holds effects until they are enacted; who sent each is the tag of the facet it came through
object gate (world : ref Port) : Gate + GateCtl = {
  state held : (int * str) list = []
  state released : int = 0
  on effect e via who = held := held @ [(who, e)]
  on enact () = (List.app (fn (who, e) => tell world.cmd("  EFFECT from " ^ Int.toString who ^ ": " ^ e ^ "\n")) held;
                 released := released + List.length held; held := []; released)
  on drop () = (held := []; released)
  on waiting () = List.length held
}
