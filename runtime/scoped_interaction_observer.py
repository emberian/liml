"""A resident policy selects a missing proof site on an admitted offer signal."""
from dataclasses import asdict

from . import scoped_interaction_protocol as protocol
from .interaction_net import identifier, natural
from .operation_program import OperationProgram, OperationReturn
from .vat import Refused


INPUT_NAMES = ("active_count", "argument", "index", "missing_count", "question",
               "result", "root", "site", "witness")
PRIORITY = ("Pair", "Bool", "Nat")


def request_policy(when, *, priority=0):
    """Compile an effect-free eligibility predicate and natural-number priority."""
    return OperationProgram.compile(dict.fromkeys(INPUT_NAMES, "Nat"), {}, PRIORITY,
                                    {"return": {"pair": [when, priority]}})


def _validate(policy):
    if (not isinstance(policy, OperationProgram) or policy.input_types != dict.fromkeys(INPUT_NAMES, "Nat")
            or policy.operation_types or policy.result_type != PRIORITY):
        raise Refused("a scoped observer policy must rank missing sites at the declared types")
    return policy


def rank_sites(kernel, policy, offer):
    """Return eligible case ids in priority order, one site per missing ground."""
    _validate(policy)
    missing = set(offer.missing)
    candidates = []
    shared = dict(active_count=len(offer.claims), missing_count=len(missing),
                  argument=offer.row[6], result=offer.row[7])
    rows = (offer.row, *offer.journal)
    for i, (site, root, question, witness) in enumerate(offer.claims):
        fact = (root, question, witness)
        if fact in missing:
            values = dict(shared, index=i, site=site, root=root, question=question, witness=witness)
            verdict = policy.run(kernel, values, evidence=rows)
            if not isinstance(verdict, OperationReturn):
                raise Refused("scoped subscriber policy attempted an operation")
            eligible, priority = verdict.value
            if eligible:
                candidates.append((priority, i, site, fact))
    best = {}
    for _, _, site, fact in sorted(candidates):
        best.setdefault(fact, site)
    return tuple(best.values())


class ScopedSubscriber:
    """One admitted signal, an immutable program and a source of addressed edit events.

    A fresh signal can emit one request. Additional explicit next_site turns
    exhaust the other eligible *distinct grounds* at a fixed offer. Neither a
    repeated display nor a repeated terminal turn reissues an attempted ground.
    Capture this subscriber and its graph together at a turn boundary.
    """

    def __init__(self, net, name, route, policy):
        self.net = net
        self.name = name
        self._route = route
        self._policy = _validate(policy)
        self._issued = {}
        # Ranking the same immutable input twice would repeat all VM calls.
        self._cached = None

    @property
    def output(self):
        return self.name + "/requests"

    @classmethod
    def attach(cls, net, name, view, policy):
        _validate(policy)
        if not identifier(name) or net.protocol(view) != ("words", "signal"):
            raise Refused("a scoped subscriber requires a named words signal")
        sink, source = name + "/offer", name + "/requests"
        for port in (sink, source):
            try:
                net.protocol(port)
            except Refused:
                continue
            raise Refused("scoped subscriber port name is already in use")
        net.node(sink, "hold", kind="words")
        net.source(source, "words", mode="event")
        return cls(net, name, net.connect(view, sink), policy)

    def react(self, kernel, *, next_site=False):
        if type(next_site) is not bool:
            raise Refused("next_site must be Boolean")
        if self.net.route(self._route.sink) != self._route:
            raise Refused("scoped subscriber offer route has changed")
        _, words = self.net.reading(self._route.sink)
        if words is None:
            return None
        key = tuple(words)
        previous = self._issued.get(key)
        if previous is not None and not next_site:
            return None
        if self._cached is None or self._cached[0] != key:
            offer = protocol.decode_offer(key)
            self._cached = key, offer, rank_sites(kernel, self._policy, offer)
        _, offer, sites = self._cached
        count = 0 if previous is None else previous
        if count == len(sites):
            self._issued[key] = count
            return None
        if count > len(sites):
            raise Refused("saved observer cursor exceeds the eligible site count")
        selected = protocol.RequestSite(sites[count])
        self.net.publish(self.output, protocol.edit_words(offer, selected))
        self._issued[key] = count + 1
        return selected

    def snapshot(self):
        return {"format": "scoped-subscriber/1", "name": self.name, "route": asdict(self._route),
                "policy": self._policy.source(), "issued": [[list(k), v] for k, v in self._issued.items()]}

    @classmethod
    def restore(cls, net, image):
        if (not isinstance(image, dict) or set(image) != {"format", "name", "route", "policy", "issued"}
                or image["format"] != "scoped-subscriber/1" or not identifier(image["name"])):
            raise Refused("invalid scoped subscriber image")
        name = image["name"]
        route = net.route(name + "/offer")
        if (route is None or asdict(route) != image["route"] or net.protocol(route.provider) != ("words", "signal")
                or net.protocol(name + "/requests") != ("words", "event")):
            raise Refused("scoped subscriber image belongs to another binding")
        rebuilt = cls(net, name, route, OperationProgram.from_source(image["policy"]))
        if not isinstance(image["issued"], list):
            raise Refused("invalid issued scoped observer turns")
        for entry in image["issued"]:
            if not isinstance(entry, list) or len(entry) != 2:
                raise Refused("invalid scoped observer cursor")
            words, count = entry
            offer = protocol.decode_offer(words)
            key = tuple(words)
            if key in rebuilt._issued or not natural(count) or count > len(offer.missing):
                raise Refused("invalid or repeated scoped observer offer cursor")
            rebuilt._issued[key] = count
        return rebuilt
