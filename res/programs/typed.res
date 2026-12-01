-- For programs/typed.txt: an object with a hole in it, and one whose state cannot be made.

interface Calc = { go : int -> int ; query sum : unit -> int }

object calc () : Calc = {
  state total : int = 0
  on go x = (total := total + (?step : int); total)
  on sum () = total
}

object stillborn () : Calc = {
  state total : int = 1 div 0
  on go x = total
  on sum () = total
}
