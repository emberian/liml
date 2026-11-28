"""Join independently attested views by the same physical alternative at each cut."""
from candle import common, observed_product
from calculus.notation import fields, nat, sequence
from . import scoped_ground, scoped_observation as scalar
from .capsule_store import digest, packed
from .language import decimal_text
from .vat import Refused


MAX_ARITY = observed_product.MAX_ARITY
KIND = 'scoped-observation-join'
CUT = ('source_ticket', 'origin', 'source', 'ticket', 'claim', 'rule', 'label', 'fact')
REQUEST = ('op', 'root', 'branch', 'ticket', 'parents')


def _axes(xs):
    if not isinstance(xs, list) or not 1 <= len(xs) <= MAX_ARITY:
        raise Refused('expected a bounded nonempty list of observation axes')
    return xs


def _cut(item):
    if not isinstance(item, dict) or item.get('kind') != 'scoped-observation' or any(k not in item for k in CUT):
        raise Refused('a join axis must be an addressed scalar observation')
    return packed([item[k] for k in CUT])


def _rows(item, side):
    rows = sequence(item.get(side), 'observation occurrences')
    if len(rows) > common.MAX_OPTIONS:
        raise Refused('too many observed alternatives')
    for row in rows:
        if not isinstance(row, list) or len(row) != 2 or not all(common._nat(x) for x in row):
            raise Refused('an observed occurrence needs a natural candidate and scalar reading')
    return rows


def joined_graphs(items):
    """Transpose proved occurrence graphs; repeated candidates and duplicate axes keep their ordinals."""
    _axes(items)
    subject = _cut(items[0])
    if any(_cut(item) != subject for item in items[1:]):
        raise Refused('observation axes name different source or receiving occurrences')
    def joint(side):
        axes = [_rows(item, side) for item in items]
        candidates = [candidate for candidate, _ in axes[0]]
        if any([candidate for candidate, _ in rows] != candidates for rows in axes[1:]):
            raise Refused('ordered raw alternatives differ across the observation axes')
        return [[candidate, [rows[i][1] for rows in axes]] for i, candidate in enumerate(candidates)]
    return joint('old_pairs'), joint('new_pairs')


def _parents(parents):
    for row in _axes(parents):
        fields(row, ('publication', 'seal'))
        fields(row['publication'], (*scalar.SUBJECT, 'registration', 'old_pairs', 'new_pairs', 'certificate'))
        for value in fields(row['seal'], ('world', 'branch', 'root')).values():
            nat(value)
    return [row['publication'] for row in parents]


def _scope(item):
    # A parent supplies one program pair and both cuts; its seal is part of
    # the public reconstruction recipe, even if another seal held the same bytes.
    references = [[row['seal'], digest(row['publication'])] for row in item['parents']]
    return [54, 6, *scoped_ground._digest_words([KIND, item['issuer'], item['ticket'], references])]


def _checked_parents(store, parents, items):
    # Resolve every independently required ledger entry before invoking either kernel.
    seals = {}
    for row in parents:
        key = packed(row['seal'])
        if key not in seals:
            seals[key] = scalar.open_seal(store, row['seal'])
        scalar.require_anchor(row['publication'], seals[key])
    verified = set()
    verified_receipts = set()
    for row, item in zip(parents, items):
        key = (packed(row['seal']), digest(item))
        if key not in verified:
            scalar._verify_admitted(store.kernel, item, seals[key[0]], verified_receipts=verified_receipts)
            verified.add(key)


def publish(store, req):
    fields(req, REQUEST)
    branch, root = decimal_text(nat(req['branch'])), decimal_text(nat(req['root']))
    registration = digest(req)
    parents = req['parents']
    items = _parents(parents)
    old, new = joined_graphs(items)
    ticket = req['ticket']
    if packed(ticket) != packed(items[0]['ticket']):
        raise Refused('a joint publication requires the original receiving ticket')
    with store.transaction(read=True):
        prior = scalar._recorded(store, root, KIND, registration)
        if prior is not None:
            return prior
        state = scalar._state_at(store, branch, ticket)
        subject = scoped_ground._subject(store, branch, state, items[0]['fact'])
        if packed(subject['claim']) != packed(items[0]['claim']):
            raise Refused('the live rule no longer offers this observed case')
    scoped_ground.check_return_authority(store, state, branch=branch)
    _checked_parents(store, parents, items)
    item = {'kind': KIND, 'issuer': {'world': store.world, 'root': req['root']}, 'ticket': ticket,
            'parents': parents, 'arity': len(items), 'old_pairs': old, 'new_pairs': new, 'registration': registration}
    item['certificate'] = observed_product.prove(_scope(item), len(items), old, new)
    with store.transaction():
        prior = scalar._recorded(store, root, KIND, registration)
        if prior is not None:
            return prior
        scalar._state_at(store, branch, ticket)
        scalar._record(store, branch, root, req, item)
    return item


def verify_publication(store, req):
    fields(req, ('op', 'observation', 'seal'))
    item = fields(req['observation'], ('kind', 'issuer', 'ticket', 'parents', 'arity', 'old_pairs', 'new_pairs',
                                       'registration', 'certificate'))
    if item['kind'] != KIND:
        raise Refused('expected a joined observation')
    scalar.require_anchor(item, scalar.open_seal(store, req['seal']))
    items = _parents(item['parents'])
    if nat(item['arity']) != len(items) or packed(item['ticket']) != packed(items[0]['ticket']):
        raise Refused('joint arity or receiving ticket differs from its supplied axes')
    registration = {'op': 'publish-scoped-observation-join', 'branch': item['ticket']['branch'],
                    'ticket': item['ticket'], 'root': item['issuer']['root'], 'parents': item['parents']}
    if digest(registration) != item['registration']:
        raise Refused('joint observation differs from its registered request')
    old, new = joined_graphs(items)
    if packed([old, new]) != packed([item['old_pairs'], item['new_pairs']]):
        raise Refused('joint readings differ from the aligned scalar occurrences')
    _checked_parents(store, item['parents'], items)
    return observed_product.verify(_scope(item), len(items), old, new, item['certificate'])
