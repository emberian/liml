"""Occurrence receipts for replay of scoped warrant itineraries, including client edits.

Local issues come from the settlement ledger. A previously unseen foreign
seal attests issuance, as for V1 ground origins. A known publication fixes
its complete evidence, including histories erased by Candle graph contraction.
"""
from calculus.notation import fields, nat, sequence
from . import scoped_ground_origins as origins, scoped_lineage
from .capsule_store import digest, packed
from .language import decimal_integer, decimal_text
from .scoped_warrant_trace import receipt_id
from .vat import Refused


def _body(record):
    return {k: v for k, v in record.items() if k not in ('route', 'source')}


def _index(records):
    index = {}
    for record in records:
        key = receipt_id(record)
        old = index.setdefault(key, record)
        if old is not record:
            # A receipt can travel through several known publications.
            if packed(_body(old)) != packed(_body(record)):
                raise Refused('conflicting history for one warrant receipt')
    return index


def _refs(image, start, end):
    for revision in range(start, end):
        turn = image['turns'][revision]
        if 'family_origins' in turn:
            keys = sequence(turn['family_origins'], 'settled family origins')
            if not keys or turn.get('status') != 'answered':
                raise Refused('warrant references require an answered family')
            for key in keys:
                scoped_lineage._hash(key)
                yield revision, key


def _subjects(index, references):
    keys = []
    for revision, key in references:
        record = index.get(key)
        if record is None or record['ticket']['revision'] != revision:
            raise Refused('warrant receipt is missing at its original parked revision')
        route = record['route']
        if route and route[0]['revision'] <= revision:
            raise Refused('warrant answer did not occur in its issuing custody')
        keys.append(key)
    return keys


def _closure(index, subjects):
    selected = set()
    pending = list(subjects)
    while pending:
        key = pending.pop()
        if key in selected:
            continue
        record = index.get(key)
        if record is None:
            raise Refused('missing source of a settled warrant')
        selected.add(key)
        pending.extend(record.get('derivation', {}).get('sources', []))
    return [index[key] for key in sorted(selected)]


def _check_edges(records, image):
    # The live branch is a common suffix while checking availability. Every
    # preceding handoff is a real publication. This marker stays in memory.
    checked = [dict(r, route=[*r['route'], None]) for r in records]
    index = _index(checked)
    for record in checked:
        origins._check_derivation(record, index, image)


def _at_branch(store, branch, state, image, epoch):
    lineage = state.get('lineage', [])
    inherited = origins._inherited(store, dict(state, image=image))
    if inherited:
        origins.validate(origins._publication(store, state['origin']), store)
    records = list(inherited)
    for record in origins._local(store, branch, state, None):
        ticket = record['ticket']
        if ticket['revision'] <= len(image['turns']) and ticket['epoch'] <= epoch:
            origins._check_source(record, image, lineage)
            records.append(record)
    _check_edges(records, image)
    return _index(records)


def _parent_cuts(store, image, lineage):
    cuts = []
    for depth in reversed(range(len(lineage))):
        item, prefix = lineage[depth], lineage[:depth]
        fields(item, ['ticket', 'child', 'prior_program', 'new_program'])
        ticket = item['ticket']
        scoped_lineage._ticket(ticket, prefix)
        child = list(map(nat, sequence(item['child'], 'warrant fork child', 2)))
        if child[0] != ticket['world'] or child[1] == ticket['branch']:
            raise Refused('warrant edit requires a distinct child at the same custodian')
        end = nat(ticket['revision'])
        if end > len(image['turns']):
            raise Refused('warrant parent lies after the child cut')
        issued = dict(image, turns=image['turns'][:end])
        source = issued['source']
        if digest(source['client']['program']) != item['new_program']:
            raise Refused('warrant fork names another child program')
        client = dict(source['client'], program=item['prior_program'])
        image = dict(issued, source=dict(source, client=client))
        if digest(image) != ticket['image']:
            raise Refused('warrant fork differs from its original parent image')
        scoped_lineage._local_split(store, item, prefix, issued)
        start = prefix[-1]['ticket']['revision'] if prefix else 0
        refs = list(_refs(image, start, end))
        if refs:
            cuts.append((ticket, image, prefix, refs))
    return reversed(cuts)


def _local_parent(store, ticket, image, lineage):
    branch = decimal_text(ticket['branch'])
    state = store.state(branch)
    if (state.get('origin') != ticket['origin'] or state.get('lineage', []) != lineage
            or state['epoch'] < ticket['epoch'] or state['kind'] != 'scoped'
            or dict(state['image'], turns=state['image']['turns'][:ticket['revision']]) != image):
        raise Refused('warrant fork parent disagrees with its local ledger')
    return _at_branch(store, branch, state, image, ticket['epoch'])


def _remote_parent(store, ticket, image, lineage, records):
    inherited = []
    known = origins._publication(store, ticket['origin'])
    if known is not None and not origins._extends(image, known, lineage):
        raise Refused('warrant fork changed its known source image')
    for record in records:
        fields(record, ['source', 'ticket', 'fact', 'donor', 'rule', 'claim', 'proof', 'route'], ['derivation'])
        route = sequence(record['route'], 'warrant parent custody route')
        if route:
            inherited.append(record)
            continue
        origins._check_source(record, image, lineage)
        old = record['ticket']
        if (record['source'] != dict(world=ticket['world'], branch=ticket['branch'], root=None)
                or any(old.get(k) != ticket[k] for k in ('world', 'branch', 'origin'))
                or old['epoch'] > ticket['epoch']
                or (known is not None and old['revision'] < known['revision'])):
            raise Refused('foreign warrant presented as a fork parent settlement')
    if inherited:
        head = inherited[0]['route'][-1]
        if origins._pin(head) != ticket['origin'] or nat(head['revision']) > ticket['revision']:
            raise Refused('warrant ancestor lacks its actual imported publication')
        archive = dict(origins._pin(head), parent=head['parent'], revision=head['revision'],
                       image=origins._prefix(image, head['revision']), lineage=lineage, ground_origins=inherited)
        origins.validate(archive, store)
        if any(not row['route'] and row['ticket']['revision'] < head['revision'] for row in records):
            raise Refused('warrant settlement predates its imported custody')
        if known is not None and (origins._hop(known) != head
                                  or any(row not in known.get('ground_origins', []) for row in inherited)):
            raise Refused('warrant ancestor differs from its known source publication')
    _check_edges(records, image)
    return _index(records)


def _ancestors(store, image, lineage, bundles, *, at_seal):
    supplied = {}
    for bundle in sequence(bundles, 'warrant ancestors'):
        fields(bundle, ['ticket', 'origins'])
        key = digest(bundle['ticket'])
        if key in supplied:
            raise Refused('duplicate warrant ancestor')
        supplied[key] = sequence(bundle['origins'], 'warrant ancestor records')
    result = []
    for ticket, prior, prefix, refs in _parent_cuts(store, image, lineage):
        key = digest(ticket)
        rows = supplied.pop(key, None)
        if ticket['world'] == store.world:
            index = _local_parent(store, ticket, prior, prefix)
        elif rows is not None:
            index = _remote_parent(store, ticket, prior, prefix, rows)
        else:
            raise Refused('missing warrant history of a foreign fork parent')
        records = _closure(index, _subjects(index, refs))
        if (rows is not None and packed(records) != packed(rows)) or (at_seal and rows is None):
            raise Refused('warrant ancestor bundle differs from its reached history')
        result.append(dict(ticket=ticket, origins=records))
    if supplied or (at_seal and packed(result) != packed(bundles)):
        raise Refused('unexpected warrant ancestor bundle')
    return result


def fork_ancestors(store, branch, state):
    """Materialize exactly the parent receipt dependencies used by past answers."""
    lineage = state.get('lineage', [])
    bundles = state.get('warrant_ancestors')
    if bundles is None and lineage and state['origin'] is not None:
        archive = origins._publication(store, state['origin'])
        if archive is None:
            raise Refused('missing publication for warrant ancestry')
        bundles = archive.get('warrant_ancestors', [])
    return _ancestors(store, state['image'], lineage, bundles or [], at_seal=False)


def _book(records, bundles, image, lineage):
    index = _index(records)
    start = lineage[-1]['ticket']['revision'] if lineage else 0
    _subjects(index, _refs(image, start, len(image['turns'])))
    ancestors = [record for bundle in bundles for record in bundle['origins']]
    return list(_index([*index.values(), *ancestors]).values())


def book(store, branch, state):
    """Historical reconstruction evidence. Reading a receipt never deposits a fact."""
    image = state['image']
    branch = decimal_text(branch)
    index = _at_branch(store, branch, state, image, state['epoch'])
    return _book(index.values(), fork_ancestors(store, branch, state), image, state.get('lineage', []))


def archive_book(store, archive):
    """Validate provenance in the published image, unwinding each actual fork."""
    known = origins._publication(store, origins._pin(archive))
    if known is not None and packed(known) != packed(archive):
        raise Refused('warrant archive differs from its pinned publication')
    image, lineage = archive['image'], archive.get('lineage', [])
    parent = origins._publication(store, archive['parent'])
    ancestor_bundles = archive.get('warrant_ancestors', [])
    if parent is not None and (not origins._extends(image, parent, lineage)
                               or packed(parent.get('warrant_ancestors', [])) != packed(ancestor_bundles)):
        raise Refused('warrant archive changed a known parent history')
    origins.validate(archive, store)
    bundles = _ancestors(store, image, lineage, ancestor_bundles, at_seal=True)
    return _book(archive.get('ground_origins', []), bundles, image, lineage)


def live_refs(records, store, branch, state, facts):
    """Read the local settlement for each paid fact whose proof snapshot survived."""
    paid = {tuple(row) for row in state.get('ground_payments', [])}
    wanted = {tuple(row) for row in facts} & paid
    if not wanted:
        return []
    owner = dict(world=store.world, branch=decimal_integer(decimal_text(branch)), epoch=state['epoch'],
                 revision=len(state['image']['turns']), image=digest(state['image']), origin=state['origin'],
                 authority=digest([state['replay_policy'], state['live_policy']]))
    lineage = digest(state['lineage']) if state.get('lineage') else None
    selected = {}
    for record in records:
        fact, ticket = tuple(record['fact']), record['ticket']
        if fact not in wanted or ticket.get('lineage') != lineage or any(ticket[k] != v for k, v in owner.items()):
            continue
        key = receipt_id(record)
        if selected.setdefault(fact, key) != key:
            raise Refused('ambiguous warrant receipts for one paid fact at this cut')
    return [selected[fact] for fact in sorted(selected)]
