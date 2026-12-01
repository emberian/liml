-- The first vat of the machine: a listener on the console device.
-- Booted by an Install whose arguments are the ports of the machine (console, clock, store).

interface Console = { device : int * int * str -> unit }
interface Timer = { subscribe : ref Ticked -> unit ; fire : int -> unit ; query count : unit -> int }
interface Ticked = { tick : int -> unit latest }
interface Anchor = { ping : unit -> unit }

fun ok r = case r of Ok x => x | Err e => raise Fail (prim show (e))
fun is_let s = if prim str_len (s) > 4 then prim substr (s, 0, 4) = "let " else False
fun find_eq s i = if i >= prim str_len (s) then 0 else if prim str_sub (s, i) = 61 then i else find_eq s (i + 1)
fun nospace s i j = if i >= j then "" else if prim str_sub (s, i) = 32 then nospace s (i + 1) j
                    else prim substr (s, i, 1) ^ nospace s (i + 1) j

-- clock ticks, handed on to whoever subscribed
object timer () : Timer = {
  state subs : (ref Ticked) list = []
  on subscribe r = subs := r :: subs
  on fire n = List.app (fn r => tell r.tick(n)) subs
  on count () = List.length subs
}

-- an object whose only use is its meta facet: declarations installed through it are the vat's
object anchor () : Anchor = { on ping () = () }

-- Type an expression; it is checked against the types of the values the listener holds, run, and shown.
-- `let x = e` keeps the value as x.  `it` is the last value.  A reference is a value like any other:
-- ask it, tell it, restrict it, and through a meta reference read and change the object behind it.
object listener (out : ref Port, clock : ref Port, disk : ref Port, machine : ref Ctl) : Console = {
  state tm : ref Timer = (new timer ()).it
  state anc : ref Meta = (new anchor ()).meta
  state tys : (str * str) list = []
  state env : (str * value) list = [("timer", prim dyn (tm)), ("console", prim dyn (out)), ("disk", prim dyn (disk)), ("machine", prim dyn (machine))]
  fun say s = tell out.cmd(s ^ "\n")
  fun run_line name body =
    case prim parse_exp (body) of
      Err e => say ("syntax: " ^ e)
    | Ok a =>
        ((let (v, t) = eval a env tys in
            (env := put (put env "it" v) name v; tys := put (put tys "it" t) name t;
             say (name ^ " = " ^ prim show (v) ^ (if t = "" then "" else "  : " ^ t))))
         handle Fail s => say ("error: " ^ s)
              | Refused r => say ("refused: " ^ prim show (r))
              | e => say ("raised: " ^ prim show (e)))
  on device (port, kind, text) =
    if port = 3 then tell tm.fire(case prim str_to_int (text) of Some n => n | None => 0)
    else if kind = 2 then
      (case prim parse (text) of
         Err e => say ("syntax: " ^ e)
       | Ok items =>
           (case ask anc.install(items) of
              Ok u => (env := put env "src" (prim dyn (items));
                       say ("loaded " ^ Int.toString (List.length items) ^ " declarations"))
            | Err es => List.app say es))
    else if is_let text then
      (let i = find_eq text 0 in
         run_line (nospace text 4 i) (prim substr (text, i + 1, prim str_len (text) - i - 1)))
    else run_line "it" text
}
