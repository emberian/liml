"""A persistent CakeML admission checker for InteractionNet(admission=...)."""
from .word_worker import WordWorker


class CheckedRouting(WordWorker):
    """Own one native worker; use as a context manager or call close()."""

    def __init__(self, executable=None):
        super().__init__("interactionNetWorker", "INTERACTION_NET_WORKER", [17, 1], executable)

    def __call__(self, bound, incoming, permitted, prior_cursor, cursor, reacts):
        # Only equality of endpoint names matters. Per-call interning keeps the
        # two routes' complete identifiers intact under an injective renaming.
        symbols = {}

        def symbol(value):
            return symbols.setdefault(value, len(symbols))

        def fields(route):
            return [symbol(route.provider), symbol(route.sink), symbol(route.slot),
                    route.epoch, symbol(route.origin)]

        old = [0] * 5 if bound is None else fields(bound)
        words = [1, int(bound is not None), *old, *fields(incoming),
                 int(permitted), 0 if prior_cursor is None else prior_cursor + 1,
                 cursor, int(reacts)]
        response = self.exchange(words)
        if len(response) != 1 or response[0] not in (0, 1, 2):
            raise RuntimeError("invalid decision from interaction-net worker")
        return response[0]
