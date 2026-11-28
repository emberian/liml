"""Reconstruct two resident observations of a parked proof case at their own cuts."""
from candle import common, observed_fiber
from calculus.notation import fields, nat, sequence
from . import scoped_ground as ground, scoped_ground_origins as origins, scoped_lineage, scoped_store
from .capsule_store import digest, packed
from .language import decimal_text
from .operation_program import OperationProgram
from .vat import Refused


INPUTS = dict.fromkeys(('candidate', 'position', 'label', 'world', 'branch', 'revision', 'epoch'), 'Nat')
REQUEST = ('op', 'root', 'branch', 'ticket', 'fact', 'label', 'origin', 'source', 'before', 'after')
SUBJECT = ('kind', 'issuer', 'ticket', 'fact', 'rule', 'claim', 'label', 'origin', 'source',
           'source_ticket', 'before', 'after')


def _scope(item):
    return [54, 5, *ground._digest_words({k: item[k] for k in SUBJECT})]


def _options(claim, label):
    for site, choices in claim['cases']:
        if site == nat(label):
            return choices
    raise Refused('the selected label is absent at its parked case')


def _read(kernel, body, label, claim, ticket, image):
    run = OperationProgram.compile(INPUTS, {}, 'Nat', body)
    values = {k: ticket[k] for k in ('world', 'branch', 'revision', 'epoch')}
    turn = image['turns'][ticket['revision'] - 1]
    journal = turn['event']['journal']
    return [[candidate, run.run(kernel, dict(values, candidate=candidate, position=position, label=label),
                                evidence=journal).value]
            for position, candidate in enumerate(_options(claim, label))]


def _graphs(kernel, item, record, image):
    return (_read(kernel, item['before'], item['source'], record['claim'], record['ticket'], image),
            _read(kernel, item['after'], item['label'], item['claim'], item['ticket'], image))


def _origin(records, identity):
    scoped_lineage._hash(identity)
    for record in records:
        if origins._receipt_id(record) == identity:
            return record
    raise Refused('the addressed proof receipt is unavailable at the observation cut')


def publish(store, req):
    fields(req, REQUEST)
    branch, root = decimal_text(nat(req['branch'])), decimal_text(nat(req['root']))
    registration = digest(req)

    def previous():
        prior = store.one('SELECT content FROM roots WHERE id=?', root)
        if prior is not None and (prior.get('kind') != 'scoped-observation' or prior['registration'] != registration):
            raise Refused('immutable root already has a different publication')
        return prior

    def snapshot():
        state = store.state(branch)
        if state.get('kind') != 'scoped' or packed(scoped_store.ticket(store, branch, state)) != packed(req['ticket']):
            raise Refused('stale or foreign scoped observation ticket')
        target = ground._subject(store, branch, state, req['fact'])
        rule = ground.rule_for(state['live_policy'], req['fact'][:2])
        record = _origin(origins.eligible(store, branch, state, req['fact'], rule['provider']), req['origin'])
        item = {k: req[k] for k in ('ticket', 'fact', 'label', 'origin', 'source', 'before', 'after')}
        item.update(kind='scoped-observation', issuer={'world': store.world, 'root': req['root']}, rule=rule,
                    claim=target['claim'], source_ticket=record['ticket'])
        return state, item, record

    with store.transaction(read=True):
        prior = previous()
        if prior is not None:
            return prior
        state, item, record = snapshot()
    ground.check_return_authority(store, state, branch=branch)
    old, new = _graphs(store.kernel, item, record, state['image'])
    # An inherited parked image may never have spent this particular older
    # receipt. Recheck its actual derivation before committing a new reading.
    common.verify(**record['claim'], witness=item['fact'][2], certificate=record['proof'])
    certificate = observed_fiber.prove(_scope(item), old, new)
    with store.transaction():
        prior = previous()
        if prior is not None:
            return prior
        _, current, _ = snapshot()
        if packed(current) != packed(item):
            raise Refused('the receiving observation subject changed during publication')
        publication = dict(item, registration=registration, old_pairs=old, new_pairs=new, certificate=certificate)
        store.db.execute('INSERT INTO roots VALUES (?,?)', (root, packed(publication)))
        store.db.execute('INSERT INTO scoped_observation_roots VALUES (?,?,?,?)',
                         (branch, digest(req['ticket']), root, digest(publication)))
        store.event(branch, op=req['op'], root=req['root'], registration=registration)
    return publication


def _verify_admitted(kernel, item, archive):
    """The caller has opened an immutable seal in its local publication or import ledger."""
    fields(item, (*SUBJECT, 'registration', 'old_pairs', 'new_pairs', 'certificate'))
    issuer = fields(item['issuer'], ('world', 'root'))
    world, root = nat(issuer['world']), nat(issuer['root'])
    ticket, image, lineage = item['ticket'], archive['image'], archive.get('lineage', [])
    scoped_lineage._ticket(ticket, lineage)
    if (item['kind'] != 'scoped-observation' or ticket['world'] != world or archive['world'] != world
            or archive['branch'] != ticket['branch'] or archive['revision'] != ticket['revision']
            or ticket['origin'] != archive['parent'] or ticket['image'] != digest(image)):
        raise Refused('observation does not name this independently opened parked image')
    if [root, digest(item)] not in archive.get('observations', []):
        raise Refused('the supplied observation was not published in this independent seal')
    request = {k: item[k] for k in REQUEST if k not in ('op', 'branch', 'root')}
    if digest(dict(request, op='publish-scoped-observation', root=root, branch=ticket['branch'])) != item['registration']:
        raise Refused('observation differs from its registered request')

    fact = list(map(nat, sequence(item['fact'], 'observed Ground', 3)))
    record = _origin(archive.get('ground_origins', []), item['origin'])
    if packed(record['ticket']) != packed(item['source_ticket']) or record['fact'] != fact:
        raise Refused('archived proof has a different ticket or Ground')
    prior = origins._check_source(record, image, lineage)
    labels, current = origins._occurrence(image, fact)
    if (packed(prior) != packed(current) or
            any(t['status'] != 'family-wait' for t in image['turns'][record['ticket']['revision']:]) or
            (len(record['route']) == 1 and record['ticket']['epoch'] > ticket['epoch'])):
        raise Refused('historical observation belongs to a different invocation or later authority')
    rule, claim = item['rule'], fields(item['claim'], ('scope', 'cases'))
    common.validate_claim(**claim)
    ground.validate_rules([rule])
    donor = rule['provider']
    table = dict(rule['cases'])
    scope = [54, 1, world, ticket['branch'], ticket['epoch'], donor['world'], donor['root'], *fact,
             *ground._digest_words([ticket['origin'], lineage, image]), *ground._digest_words(rule)]
    if (rule['ground'] != fact[:2] or donor != record['donor'] or donor['world'] == world or
            claim['scope'] != scope or any(k not in table for k in labels) or
            packed(claim['cases']) != packed([[k, table[k]] for k in labels])):
        raise Refused('receiving rule disagrees with this reached family or donor')
    old, new = _graphs(kernel, item, record, image)
    if packed([old, new]) != packed([item['old_pairs'], item['new_pairs']]):
        raise Refused('stored readings differ from resident execution at the archived cuts')
    common.verify(**record['claim'], witness=fact[2], certificate=record['proof'])
    return observed_fiber.verify(_scope(item), old, new, item['certificate'])


def verify_publication(store, req):
    fields(req, ('op', 'observation', 'seal'))
    address = fields(req['seal'], ('world', 'branch', 'root'))
    with store.transaction(read=True):
        archive = origins._publication(store, scoped_store.pin(address))
        if archive is None:
            raise Refused('verification needs a locally published or independently imported scoped seal')
    return _verify_admitted(store.kernel, req['observation'], archive)
