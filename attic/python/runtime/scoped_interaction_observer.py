"""A resident policy selects proof requests, editions and continuations on an admitted offer signal."""
from dataclasses import asdict

from . import scoped_interaction_protocol as protocol
from .interaction_net import identifier, natural
from .operation_program import OperationProgram, OperationReturn
from .vat import Refused


INPUT_NAMES = ("active_count", "argument", "index", "missing_count", "question",
               "result", "root", "site", "witness")
CONTROL_NAMES = ("active_count", "argument", "case_count", "catalog_count", "edition", "index",
                 "kind", "missing_count", "name", "question", "result", "root", "target_count",
                 "target_edition", "witness")
PRIORITY = ("Pair", "Bool", "Nat")


def _ranker(names, when, priority):
    return OperationProgram.compile(dict.fromkeys(names, "Nat"), {}, PRIORITY,
                                    {"return": {"pair": [when, priority]}})


def request_policy(when, *, priority=0):
    """Compile a predicate and priority over the original proof-request interface."""
    return _ranker(INPUT_NAMES, when, priority)


def control_policy(when, *, priority=0):
    """Compile a predicate and priority over requests (0), adoptions (1) and paid resume (2)."""
    return _ranker(CONTROL_NAMES, when, priority)


def _menu_policy(policy):
    if isinstance(policy, OperationProgram) and not policy.operation_types and policy.result_type == PRIORITY:
        if policy.input_types == dict.fromkeys(INPUT_NAMES, "Nat"):
            return False
        if policy.input_types == dict.fromkeys(CONTROL_NAMES, "Nat"):
            return True
    raise Refused("a scoped observer policy must rank offered controls at the declared types")


def _candidates(offer, menu):
    """Yield the action, its deduplication key and its declared scalar valuation."""
    missing = set(offer.missing)
    size = len(offer.claims)
    common = dict(active_count=size, missing_count=len(missing),
                  argument=offer.row[6], result=offer.row[7])
    if menu:
        version, count = offer.family[2], len(offer.family[3])
        common.update(case_count=count, catalog_count=len(offer.editions), edition=version,
                      target_count=count, target_edition=version)
    for i, (site, root, question, witness) in enumerate(offer.claims):
        fact = (root, question, witness)
        if fact in missing:
            values = dict(common, index=i, root=root, question=question, witness=witness)
            if menu:
                values.update(kind=0, name=site)
            else:
                values["site"] = site
            yield protocol.RequestSite(site), (0, fact), values
    if menu:
        for j, (name, target) in enumerate(offer.editions):
            values = dict(common, index=size + j, kind=1, name=name, root=0, question=0, witness=0)
            values.update(target_count=len(target[3]), target_edition=target[2])
            yield protocol.AdoptEdition(name), (1, name), values
        if not missing:
            yield protocol.Resume(), (2, 0), dict(common, index=size + len(offer.editions),
                                                  kind=2, name=0, root=0, question=0, witness=0)


def rank_actions(kernel, policy, offer):
    """Rank actionable commands, breaking ties by offer order and sharing duplicate proof requests."""
    menu = _menu_policy(policy)
    rows = (offer.row, *offer.journal)
    eligible = []
    for action, key, values in _candidates(offer, menu):
        verdict = policy.run(kernel, values, evidence=rows)
        if not isinstance(verdict, OperationReturn):
            raise Refused("scoped subscriber policy attempted an operation")
        enabled, priority = verdict.value
        if enabled:
            eligible.append((priority, key, action))
    # Python's stable sort preserves authored ordinals through equal grades.
    best = {}
    for _, key, action in sorted(eligible, key=lambda candidate: candidate[0]):
        best.setdefault(key, action)
    return tuple(best.values())


def rank_sites(kernel, policy, offer):
    """Return eligible case ids in priority order for a proof-request policy."""
    if _menu_policy(policy):
        raise Refused("rank_sites requires a proof-request policy")
    return tuple(action.case_id for action in rank_actions(kernel, policy, offer))


class ScopedSubscriber:
    """One admitted signal, an immutable program and a source of addressed edit events.

    A fresh signal can emit one command. Explicit next_action turns exhaust the
    remaining eligible commands at that offer. Requests sharing one ground use
    the highest ranked site. A repeated display never resets the cursor.
    Capture this subscriber and its graph together at a turn boundary.
    """

    def __init__(self, net, name, route, policy):
        self.net = net
        self.name = name
        self._route = route
        self._menu = _menu_policy(policy)
        self._policy = policy
        self._issued = {}
        # Ranking the same immutable input twice would repeat all VM calls.
        self._cached = None

    @property
    def output(self):
        return self.name + "/requests"

    @classmethod
    def attach(cls, net, name, view, policy):
        _menu_policy(policy)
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

    def react(self, kernel, *, next_site=False, next_action=False):
        if type(next_site) is not bool or type(next_action) is not bool:
            raise Refused("next_site and next_action must be Boolean")
        if self.net.route(self._route.sink) != self._route:
            raise Refused("scoped subscriber offer route has changed")
        _, words = self.net.reading(self._route.sink)
        if words is None:
            return None
        key = tuple(words)
        previous = self._issued.get(key)
        if previous is not None and not (next_site or next_action):
            return None
        if self._cached is None or self._cached[0] != key:
            offer = protocol.decode_offer(key)
            self._cached = key, offer, rank_actions(kernel, self._policy, offer)
        _, offer, actions = self._cached
        count = 0 if previous is None else previous
        if count == len(actions):
            self._issued[key] = count
            return None
        if count > len(actions):
            raise Refused("saved observer cursor exceeds the eligible action count")
        selected = actions[count]
        self.net.publish(self.output, protocol.edit_words(offer, selected))
        self._issued[key] = count + 1
        return selected

    def snapshot(self):
        return {"format": "scoped-subscriber/2" if self._menu else "scoped-subscriber/1",
                "name": self.name, "route": asdict(self._route),
                "policy": self._policy.source(), "issued": [[list(k), v] for k, v in self._issued.items()]}

    @classmethod
    def restore(cls, net, image):
        if (not isinstance(image, dict) or set(image) != {"format", "name", "route", "policy", "issued"}
                or image["format"] not in ("scoped-subscriber/1", "scoped-subscriber/2") or not identifier(image["name"])):
            raise Refused("invalid scoped subscriber image")
        name = image["name"]
        route = net.route(name + "/offer")
        if (route is None or asdict(route) != image["route"] or net.protocol(route.provider) != ("words", "signal")
                or net.protocol(name + "/requests") != ("words", "event")):
            raise Refused("scoped subscriber image belongs to another binding")
        rebuilt = cls(net, name, route, OperationProgram.from_source(image["policy"]))
        if rebuilt._menu != (image["format"] == "scoped-subscriber/2"):
            raise Refused("subscriber format and policy interface disagree")
        if not isinstance(image["issued"], list):
            raise Refused("invalid issued scoped observer turns")
        for entry in image["issued"]:
            if not isinstance(entry, list) or len(entry) != 2:
                raise Refused("invalid scoped observer cursor")
            words, count = entry
            offer = protocol.decode_offer(words)
            key = tuple(words)
            bound = len(offer.missing)
            if rebuilt._menu:
                bound += len(offer.editions) + int(not offer.missing)
            if key in rebuilt._issued or not natural(count) or count > bound:
                raise Refused("invalid or repeated scoped observer offer cursor")
            rebuilt._issued[key] = count
        return rebuilt
