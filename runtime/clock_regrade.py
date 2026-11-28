"""Interpret a proposed clock program at an armed cut and check its visible futures."""
from dataclasses import dataclass

from .clock_ports import ClockPorts
from .operation_program import OperationProgram, OperationReturn
from .vat import Refused

INPUTS = {"armed": "Bool", "count": "Nat", "fiber": "Nat", "known": "Bool",
          "name": "Nat", "permitted": "Bool", "visible": "Bool"}


class RegradeRefused(Refused):
    def __init__(self, word, port):
        self.word, self.port = word, port
        super().__init__(f"clock change alters visible port {port} after probes {list(word)}")


@dataclass(frozen=True)
class Landing:
    chart: ClockPorts
    armed: tuple


def regrade(kernel, source, chart, armed, *, fresh=(), inputs, visible):
    """Run ordinary lexical source for each name in the receiving domain.

    The result at one name is (armed at landing, destination fiber). New
    names start unarmed. The owner supplies its allowed probes and visible
    names independently of source, including fresh names it could access.
    """
    program = OperationProgram.from_source(source)
    if (program.operation_types or program.input_types != INPUTS
            or program.result_type != ("Pair", "Bool", "Nat")):
        raise Refused("expected a pure clock program returning (Bool, Nat)")
    live, permitted, view = set(armed), tuple(inputs), tuple(visible)
    if not live <= chart.grade.keys():
        raise Refused("the cut contains an unknown armed port")
    domains = (tuple(fresh), permitted, view)
    if any(type(n) is not int or n < 0 for domain in domains for n in domain):
        raise Refused("clock domain names must be natural numbers")
    names = sorted(chart.grade.keys() | set(domains[0]))
    permitted_set, visible_set = set(permitted), set(view)
    grades, target = {}, []
    for name in names:
        row = {"name": name, "known": name in chart.grade, "armed": name in live,
               "fiber": chart.grade.get(name, 0), "count": len(live),
               "permitted": name in permitted_set, "visible": name in visible_set}
        result = program.run(kernel, row)
        if not isinstance(result, OperationReturn):
            raise Refused("an unresolved call cannot select a clock fiber")
        enabled, grades[name] = result.value
        if enabled:
            target.append(name)
    candidate = ClockPorts(grades)
    failure = chart.separating_probe(live, candidate, target, inputs=permitted, visible=view)
    if failure is not None:
        raise RegradeRefused(*failure)
    return Landing(candidate, tuple(target))
