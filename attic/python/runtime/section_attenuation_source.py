"""Select an onward delegation by running a resident on its parent's public view."""
from calculus.notation import fields, sequence
from . import section_view, section_view_native
from .operation_program import OperationCursor, OperationProgram
from .vat import Refused


def select(store, binding, program):
    """Return the primitive rules, public reads and original menu position."""
    if isinstance(program, list):
        return program, [], None
    fields(program, ["resident", "inputs", "alternatives"])
    alternatives = sequence(program["alternatives"], "delegation alternatives")
    if not alternatives:
        raise Refused("expected a nonempty menu of delegation rule lists")
    # Every potential continuation names a well-formed primitive program.
    # Its reads and permission checks take place after the resident selects it.
    from .section_attenuation import program_words
    for rules in alternatives:
        program_words(rules)
    resident = OperationProgram.from_source(program["resident"])
    if resident.result_type != "Nat":
        raise Refused("the delegation resident must return a natural alternative index")
    if any(section_view.METHODS.get(name) != signature for name, signature in resident.operation_types.items()):
        raise Refused("the delegation resident declared an unknown view method or incompatible signature")

    # OperationProgram checks the complete lexical input context. There are
    # no ambient evidence rows; each resume receives only a public answer.
    cursor = resident.cursor(store.kernel, program["inputs"])
    methods = section_view.allowed(binding)
    trace = []
    table = None
    while isinstance(cursor, OperationCursor):
        method, argument = cursor.call.operation, cursor.call.argument
        if section_view_native.METHOD_CODES[method] not in methods:
            raise Refused(f"the delegation resident requested an unheld section method ({method})")
        if table is None:
            table = section_view_native.table(binding["rows"])
        answer = section_view_native.read(section_view._worker(store), table, method, argument)
        trace.append({"method": method, "argument": list(argument) if isinstance(argument, tuple) else argument,
                      "answer": list(answer) if isinstance(answer, tuple) else answer})
        cursor = cursor.resume(store.kernel, answer)
    if cursor.value >= len(alternatives):
        raise Refused("the delegation resident selected an index outside its authored menu")
    return alternatives[cursor.value], trace, cursor.value


def resolve(store, binding, program):
    """Evaluate a proposal for consumers which need its rules and read journal."""
    rules, trace, _ = select(store, binding, program)
    return rules, trace
