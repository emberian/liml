"""Journal for one trusted custodian. Each accepted JSON turn is one SQLite transaction."""
from __future__ import annotations

from contextlib import closing, contextmanager
import sqlite3
import subprocess
import sys

from calculus.check import check as check_judgment
from calculus.notation import fields as request_fields
from . import circle_warrants, scoped_ground, scoped_ground_origins, scoped_ground_transport, scoped_strategy_store
from . import capsule_evidence, capsule_store, conversion_evidence, conversion_replies, conversion_store, escrow, language, foliation_store, guarded_holes, growing_requests, hole_provider, json_words, live_custodian
from . import membrane_channels, membrane_program, membrane_return, membrane_store, scoped_store
from . import coordinate_instruments, coordinate_store, field_audit, field_forecast_donor, field_regraft, field_store, function_store, script_store


def packed(value):
    return json_words.dumps(value, sort_keys=True)


def nat(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a natural number")
    return value


def vector(value, size):
    if not isinstance(value, list) or len(value) != size:
        raise ValueError(f"expected {size} natural numbers")
    return [nat(n) for n in value]


SCHEMA = """
CREATE TABLE IF NOT EXISTS identity (singleton INTEGER PRIMARY KEY CHECK(singleton = 1), world TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS roots (id TEXT PRIMARY KEY, content TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS answers (intent TEXT PRIMARY KEY, statement TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS branches (id TEXT PRIMARY KEY, state TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS objects (
  branch TEXT NOT NULL, key TEXT NOT NULL, record TEXT NOT NULL, PRIMARY KEY(branch,key)
);
CREATE TABLE IF NOT EXISTS journal (
  sequence INTEGER PRIMARY KEY, branch TEXT NOT NULL, event TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS journal_branch ON journal(branch,sequence);
"""


class Store:
    def __init__(self, path, world, kernel):
        self.world = nat(world)
        self.kernel = kernel
        self.db = sqlite3.connect(path, timeout=20, isolation_level=None)
        # Grants, guarded targets and writer custody are decided by this store's worker.
        self.live = live_custodian.LiveCustodian(self.db)
        try:
            self.db.execute("PRAGMA synchronous=FULL")
            from . import section_view
            self.db.executescript(SCHEMA + live_custodian.SCHEMA + guarded_holes.SCHEMA + hole_provider.SCHEMA + escrow.SCHEMA
                                  + growing_requests.SCHEMA + capsule_evidence.SCHEMA + capsule_store.SCHEMA
                                  + conversion_store.SCHEMA + script_store.SCHEMA + field_store.SCHEMA
                                  + coordinate_store.SCHEMA + function_store.SCHEMA
                                  + membrane_channels.SCHEMA + membrane_store.SCHEMA + membrane_return.SCHEMA
                                  + scoped_store.SCHEMA + scoped_ground.SCHEMA + scoped_ground_origins.SCHEMA
                                  + scoped_ground_transport.SCHEMA + scoped_strategy_store.SCHEMA + section_view.SCHEMA)
            with self.transaction():
                self.db.execute("INSERT OR IGNORE INTO identity VALUES (1,?)", (language.decimal_text(world),))
                if self.db.execute("SELECT world FROM identity WHERE singleton=1").fetchone()[0] != language.decimal_text(world):
                    raise ValueError("store belongs to another world")
        except BaseException:
            self.close()
            raise

    def close(self):
        worker = getattr(self, "_section_view_worker", None)
        if worker is not None:
            worker.close()
        self.live.close()
        self.db.close()

    @contextmanager
    def transaction(self, *, read=False):
        self.db.execute("BEGIN" if read else "BEGIN IMMEDIATE")
        try:
            yield
            self.db.commit()
        except BaseException:
            self.db.rollback()
            self.live.forget()
            raise

    def one(self, query, *params):
        match = self.db.execute(query, params).fetchone()
        return None if match is None else json_words.loads(match[0])

    def event(self, branch, **fields):
        self.db.execute("INSERT INTO journal (branch,event) VALUES (?,?)", (branch, packed(fields)))

    def state(self, branch):
        state = self.one("SELECT state FROM branches WHERE id=?", branch)
        if state is None:
            raise ValueError("unknown branch")
        return state

    def save(self, branch, state):
        escrow.observe(self, branch, state)
        self.db.execute("UPDATE branches SET state=? WHERE id=?", (packed(state), branch))

    def new_branch(self, branch, state):
        if self.one("SELECT state FROM branches WHERE id=?", branch) is not None:
            raise ValueError("branch id in use")
        self.db.execute("INSERT INTO branches VALUES (?,?)", (branch, packed(state)))

    def fresh(self, branch, program):
        program = language.instantiate(program, {})
        state = dict(program=program, pc=0, rows=[], pending=None, parent=None, conflict=None, emission=None)
        self.new_branch(branch, state)
        self.event(branch, op="start", program=program)
        return True

    def publish(self, root, entries, image=None):
        if not isinstance(entries, list):
            raise ValueError("expected root entries")
        entries = sorted(vector(entry, 3) for entry in entries)
        if len({(m, a) for m, a, _ in entries}) != len(entries):
            raise ValueError("duplicate method and argument at root")
        content = {"kind": "table", "entries": entries}
        if image is not None:
            content.update(kind="image", image=image)
        previous = self.one("SELECT content FROM roots WHERE id=?", language.decimal_text(root))
        if previous is None:
            self.db.execute("INSERT INTO roots VALUES (?,?)", (language.decimal_text(root), packed(content)))
        elif previous != content:
            raise ValueError("immutable root already has different contents")
        return True

    def answer(self, question, *, explain=False):
        caller, branch, slot, world, root, method, arg = question
        if world != self.world:
            raise ValueError("query addressed to another world")
        if hole_provider.recall(self, caller, branch, slot) is not None:
            raise ValueError("intent already names a witness question")
        intent = packed([caller, branch, slot])
        statement = self.one("SELECT statement FROM answers WHERE intent=?", intent)
        if statement is not None:
            if statement[:-1] != question:
                raise ValueError("intent already names a different question")
            return statement
        if explain:
            return None
        content = self.one("SELECT content FROM roots WHERE id=?", language.decimal_text(root))
        if content is None:
            raise ValueError("unknown pinned root")
        for m, a, value in content.get("entries", []):
            if (m, a) == (method, arg):
                statement = [*question, value]
                self.db.execute("INSERT INTO answers VALUES (?,?)", (intent, packed(statement)))
                return statement
        raise ValueError("no such method/argument at pinned root")

    def write(self, branch, key, version, value, citations, proof_refs=()):
        old = self.one("SELECT record FROM objects WHERE branch=? AND key=?", branch, language.decimal_text(key))
        current = 0 if old is None else old["version"]
        if current != version:
            return dict(op="conflict", key=key, expected=version, actual=current,
                        value=value, citations=citations)
        record = dict(key=key, version=current + 1, value=value, citations=citations)
        if proof_refs:
            record["witness_citations"] = proof_refs
        self.db.execute("INSERT OR REPLACE INTO objects VALUES (?,?,?)",
                        (branch, language.decimal_text(key), packed(record)))
        return {"op": "put", **record}

    def tick(self, branch, state):
        if state.get("emission") is not None:
            return state["emission"]
        if state["conflict"] is not None:
            return state["conflict"]
        if state["pending"] is not None:
            return {"op": "ask", "question": state["pending"]}
        pc = state["pc"]
        program = state["program"]
        checked = []
        if state.get("holes"):
            checked = language.witness_reads_at(program, pc)
            if pc < len(program) and "regraft" in program[pc]:
                proposal = foliation_store.proposal_of(state)
                checked = sorted(set(checked).union(proposal.get("holes", [])))
                if checked:
                    refused = foliation_store.regraft(self, branch, state, check_authority_only=True)
                    if refused is not None:
                        if state.get("witness_pending") is not None:
                            guarded_holes.retire_pending(self, branch, state, refused["reason"])
                        return refused
            if state.get("witness_pending") is not None:
                waiting = guarded_holes.resume_pending(self, branch, state)
                if waiting is not None:
                    return waiting
            needed = guarded_holes.require_current(self, branch, state, checked)
            if needed is not None:
                return needed
        step = language.plan(program, state["rows"], pc, {}, self.kernel,
                             witnesses=guarded_holes.values(state))
        proof_refs = guarded_holes.citations(state, checked)
        if proof_refs:
            step["witness_citations"] = proof_refs
        if step["op"] == "await-common":
            return guarded_holes.open_hole(self, branch, state, step)
        if step["op"] == "stage":
            return foliation_store.stage(self, branch, state, step)
        if step["op"] == "refoliate":
            return foliation_store.refoliate(self, branch, state, step)
        if step["op"] == "regraft":
            return foliation_store.regraft(self, branch, state, step)
        if step["op"] == "ask":
            slot = state.get("next_slot", len(state["rows"]))
            question = [self.world, language.decimal_integer(branch), slot, step["world"], step["root"],
                        step["method"], step["arg"]]
            state.update(pending=question, next_slot=slot + 1)
            self.save(branch, state)
            refs = [state["rows"][i] for i in language.reads_at(state["program"], state["pc"])]
            event = dict(op="ask", pc=state["pc"], question=question, citations=refs)
            if proof_refs:
                event["witness_citations"] = proof_refs
            self.event(branch, **event)
            return {"op": "ask", "question": question}
        if step["op"] == "put":
            refs = [state["rows"][i] for i in step["cite"]]
            effect = self.write(branch, step["key"], step["version"], step["value"], refs, proof_refs)
            self.event(branch, pc=state["pc"], **effect)
            if effect["op"] == "conflict":
                state["conflict"] = effect
            else:
                state["pc"] += 1
            self.save(branch, state)
            return effect
        if step["op"] == "emit":
            citations = [state["rows"][index] for index in step["cite"]]
            result = {"op": "emit", "form": step["form"], "citations": citations}
            if proof_refs:
                result["witness_citations"] = proof_refs
            self.event(branch, pc=state["pc"], **result)
            state.update(emission=result, pc=state["pc"] + 1)
            self.save(branch, state)
            return result
        return step

    def deliver(self, branch, state, statement):
        # The trusted relay owns this entry point. This binds its observed answer
        # to a ticket. Custody itself is the relay's precondition.
        if statement[0:2] != [self.world, language.decimal_integer(branch)]:
            raise ValueError("statement belongs to another caller or branch")
        if statement in state["rows"] or statement in state.get("evidence", []):
            return {"accepted": True, "duplicate": True}
        pending = state["pending"]
        if pending is None or not self.kernel.admits(pending, statement):
            raise ValueError("statement does not match the pending question")
        demand = state.pop("evidence_demand", None)
        if demand is None:
            self.event(branch, op="deliver", pc=state["pc"], statement=statement)
            state["rows"].append(statement)
            state["pc"] += 1
        else:
            self.event(branch, op="deliver-evidence", pc=state["pc"], statement=statement, demand=demand)
            state.setdefault("evidence", []).append(statement)
        state.update(pending=None, next_slot=max(state.get("next_slot", 0), statement[2] + 1))
        foliation_store.refresh(self, state)
        self.save(branch, state)
        return {"accepted": True, "duplicate": False}

    def inspect(self, branch, state):
        records = self.db.execute("SELECT record FROM objects WHERE branch=?", (branch,))
        objects = sorted((json_words.loads(item[0]) for item in records), key=lambda obj: obj["key"])
        events = self.db.execute("SELECT sequence,event FROM journal WHERE branch=? ORDER BY sequence", (branch,))
        return {**state, "branch": language.decimal_integer(branch), "world": self.world, "objects": objects,
                "events": [dict(json_words.loads(data), sequence=seq) for seq, data in events]}

    def fork(self, branch, state, child):
        # History and citations copy as facts. A pending local slot is reissued
        # by the child's next tick with its own identity; no authority crosses.
        seq = self.db.execute("SELECT MAX(sequence) FROM journal WHERE branch=?", (branch,)).fetchone()[0]
        parent = {"branch": language.decimal_integer(branch), "sequence": seq}
        copy = {**state, "pending": None, "evidence_demand": None, "parent": parent}
        if state.get("witness_pending") is not None:
            copy["next_slot"] = state["witness_pending"]["question"]["slot"]
            copy["witness_pending"] = None
        if state.get("holes"):
            # The parent receipt remains inspectable. Its branch-scoped claim
            # cannot discharge a read at the child's cut.
            copy["holes"] = [dict(h, status="open", no_offer=None) for h in state["holes"]]
        if state["pending"] is not None:
            # Keep the outstanding slot position on this new branch. Changing
            # the branch identifier already gives the child a fresh question.
            copy["next_slot"] = state["pending"][2]
        if copy.get("proposal") is not None:
            copy["proposal"] = {**state["proposal"], "editors": []}
        self.new_branch(child, copy)
        self.db.execute("INSERT INTO objects SELECT ?,key,record FROM objects WHERE branch=?",
                        (child, branch))
        self.event(child, op="fork", parent=parent, pc=state["pc"])
        return True

    def dispatch(self, req):
        op = req["op"]
        if op == "scoped-ground-question":
            return scoped_ground.question(self, req)
        if op == "publish-circle-warrant":
            return circle_warrants.publish(self, req)
        if op == "install-circle-warrant":
            return circle_warrants.install(self, req)
        if op == "judge-circle-warrant":
            return circle_warrants.judge(self, req)
        if op in ("publish-channel", "read-channel", "recall-channel"):
            return membrane_channels.handle(self, req)
        if op == "import-membrane-proposal":
            image = req["image"]
            membrane_store.verify_image(self, image)
            membrane_store.remember(self, image["world"], image["root"], image)
            return True
        if op == "capsule-cut":
            return capsule_evidence.cut(self, req)
        if op == "publish-capsule-replies":
            return capsule_evidence.publish(self, req["root"], req["facts"])
        if op == "answer-capsule":
            return capsule_evidence.answer(self, req["question"])
        if op == "recall-capsule":
            return capsule_evidence.recall(self, req["caller"], req["branch"], req["slot"])
        if op == "publish-measurement":
            return coordinate_instruments.publish(self, req)
        if op == "publish-coordinate-observer":
            return coordinate_store.publish_observer(self, req)
        if op == "answer-measurement":
            return coordinate_instruments.answer(self, req["question"])
        if op == "recall-measurement":
            return coordinate_instruments.recall(self, req["caller"], req["branch"], req["slot"])
        if op == "publish-conversion-replies":
            return conversion_replies.publish(self, req["root"], req["replies"])
        if op == "answer-flight":
            return conversion_replies.answer(self, req["question"])
        if op == "recall-flight":
            return conversion_replies.recall(self, req["caller"], req["branch"], req["slot"])
        if op == "publish-field-forecast":
            return field_forecast_donor.publish(self, req)
        if op == "answer-field-forecast":
            return field_forecast_donor.answer(self, req["question"])
        if op == "recall-field-forecast":
            return field_forecast_donor.recall(self, req["caller"], req["branch"], req["slot"])
        if op == "verify-framed-future":
            return field_audit.future(self, req)
        if op == "verify-hole-future":
            request_fields(req, ["op", "archive"])
            cut = growing_requests.current_cut(self)
            verdict = check_judgment(dict(req, facts=cut["facts"]), kernel=self.kernel)
            return dict(verdict, cut_version=cut["version"])
        if op == "growth-cut":
            return growing_requests.change_cut(self, req)
        if op == "publish-run-callback":
            return growing_requests.publish_run(self, req)
        if op == "publish-callbacks":
            return growing_requests.publish(self, req["root"], req["callbacks"])
        if op == "answer-callback":
            return growing_requests.answer(self, req["question"])
        if op == "recall-callback":
            return growing_requests.recall(self, req["caller"], req["branch"], req["slot"])
        if op.startswith("escrow-"):
            return escrow.dispatch(self, req)
        if op == "publish-history":
            return foliation_store.publish_history(self, req)
        if op == "publish-conversion-proofs":
            return conversion_evidence.publish(self, req)
        if op == "publish-witnesses":
            return hole_provider.publish(self, req["root"], req["candidates"])
        if op in ("recall-witness", "recall-fact"):
            return hole_provider.recall(self, req["caller"], req["branch"], req["slot"])
        if op == "target":
            return foliation_store.target(self, req["key"])
        if op in ("grant", "revoke"):
            return foliation_store.change_grant(self, req)
        if op in ("publish", "publish-image", "publish-slice", "trace-slice", "root-info"):
            root = nat(req["root"])
            if op == "root-info":
                return self.one("SELECT content FROM roots WHERE id=?", language.decimal_text(root))
            if op == "publish":
                return self.publish(root, req["entries"])
            if __package__:
                from . import observations
            else:
                import observations
            if op == "publish-slice":
                return self.publish(root, observations.read_slice(req["slice"]))
            if op == "trace-slice":
                content = self.one("SELECT content FROM roots WHERE id=?", language.decimal_text(root))
                if content is None or content["kind"] != "image":
                    raise ValueError("expected a published image root")
                return observations.trace_slice(content["entries"], req["cuts"])
            image = req["image"]
            return self.publish(root, observations.trace_index(image, self.kernel.executable), image)
        if op in ("answer", "explain"):
            return self.answer(vector(req["question"], 7), explain=(op == "explain"))
        branch = language.decimal_text(nat(req["branch"]))
        if op == "publish-membrane":
            return membrane_program.capture(self, branch, req)
        if op == "open-membrane-return":
            return membrane_return.open_return(self, branch, req)
        if op == "accept-membrane-return":
            return membrane_return.accept_return(self, branch, req)
        if op == "install-membrane":
            image = req["image"]
            if image.get("kind") == "membrane-source":
                pin = image["source"]
            else:
                pin = image
            return membrane_store.install(self, branch, image, {"world": pin["world"], "root": pin["root"]})
        if op == "start-scoped":
            return scoped_store.start(self, branch, req)
        if op == "install-scoped":
            return scoped_store.install(self, branch, req)
        if op == "start-function":
            return function_store.start(self, branch, req)
        if op == "install-function":
            return function_store.install(self, branch, req)
        if op == "start-script":
            return script_store.start(self, branch, req)
        if op == "install-script":
            return script_store.install(self, branch, req)
        if op == "start-coordinate":
            return coordinate_store.start(self, branch, req)
        if op == "start-fields":
            return field_store.start(self, branch, req)
        if op == "regraft-fields":
            return field_regraft.start(self, branch, req)
        if op == "install-fields":
            return field_store.install(self, branch, req)
        if op == "start-conversion":
            return conversion_store.capture(self, branch, req)
        if op == "install-conversion":
            return conversion_store.install(self, branch, req)
        if op == "start-capsule":
            return capsule_store.start(self, branch, req)
        if op == "install-capsule":
            return capsule_store.install(self, branch, req)
        if op == "archive-growth":
            return growing_requests.archive(self, branch, req["request"], req.get("providers", []))
        if op == "start":
            return self.fresh(branch, req["program"])
        if op in ("quote", "plant", "refine"):
            if __package__:
                from .forms import quote_form, read_form
            else:
                from forms import quote_form, read_form
            if op == "plant":
                return self.fresh(branch, read_form(req["form"]))
            current = self.state(branch)
            if current.get("kind") == "membrane":
                raise ValueError("use edit-membrane to change a portable read binding")
            source = current["program"]
            if op == "quote":
                return quote_form(source, req["edits"])
            if __package__:
                from .refine import refine_read
            else:
                from refine import refine_read
            return refine_read(quote_form(source, []), nat(req["pc"]), req["fragment"])
        state = self.state(branch)
        if op == "inspect":
            return self.inspect(branch, state)
        if state.get("kind") == "scoped":
            return scoped_store.handle(self, branch, state, req)
        if state.get("kind") == "function":
            return function_store.handle(self, branch, state, req)
        if state.get("kind") == "membrane":
            return membrane_store.handle(self, branch, state, req)
        if state.get("kind") == "coordinate":
            return coordinate_store.handle(self, branch, state, req)
        if state.get("kind") == "fields":
            if op in ("guard-field-forecast", "chart-field-forecast", "field-forecast-question", "deliver-field-forecast"):
                from . import field_forecast_store
                return field_forecast_store.handle(self, branch, state, req)
            if op == "field-history":
                return field_audit.audit(self, branch, state, req)
            return field_store.handle(self, branch, state, req)
        if state.get("kind") == "script":
            return script_store.handle(self, branch, state, req)
        if state.get("kind") in ("conversion-source", "conversion"):
            return conversion_store.handle(self, branch, state, req)
        if state.get("kind") == "capsule":
            return capsule_store.handle(self, branch, state, req)
        if state.get("kind") == "grow-request":
            if op == "output":
                return state["completed"]
            if op == "route-callback":
                return growing_requests.route(self, branch, state, req["provider"])
            if op == "fork":
                return growing_requests.fork(self, branch, state, req)
            if op == "deliver-callback":
                return growing_requests.deliver(self, branch, state, req["reply"])
            if op in ("tick", "callback-question"):
                result = growing_requests.tick(self, branch, state)
                if op == "callback-question" and result["op"] != "ask-callback":
                    raise ValueError("resident is not issuing a callback question")
                return result
            raise ValueError("unknown growth resident operation")
        if op == "output":
            emission = state.get("emission")
            return None if emission is None else emission["form"]
        if op == "tick":
            return self.tick(branch, state)
        if op == "witness-question":
            step = self.tick(branch, state)
            if step["op"] != "ask-witness":
                # The enclosing transaction rolls back any speculative turn.
                raise ValueError("resident is not issuing a witness question")
            return step
        if op == "allow-observer":
            return foliation_store.allow_observer(self, branch, state, req["editor"])
        if op == "request-evidence":
            return foliation_store.request_evidence(self, branch, state, req["demand"])
        if op == "deliver":
            return self.deliver(branch, state, vector(req["statement"], 8))
        if op == "fork":
            return self.fork(branch, state, language.decimal_text(nat(req["child"])))
        if op == "fill":
            program = language.instantiate(state["program"], req["bindings"])
            frozen = state["pc"] + int(state["pending"] is not None or state["conflict"] is not None
                                      or state.get("witness_pending") is not None
                                      or any(h["pc"] == state["pc"] for h in state.get("holes", [])))
            if program[:frozen] != state["program"][:frozen]:
                raise ValueError("fill would change a spent or issued step")
            state["program"] = program
            self.save(branch, state)
            self.event(branch, op="fill", pc=state["pc"], bindings=req["bindings"])
            return True
        if op == "edit":
            result = self.write(branch, nat(req["key"]), nat(req["version"]), nat(req["value"]), [])
            self.event(branch, op="edit", result=result)
            return result
        raise ValueError("unknown journal operation")

    def turn(self, req):
        if not isinstance(req, dict) or not isinstance(req.get("op"), str):
            raise ValueError("expected a request object")
        from . import generative_vat
        if req["op"] in generative_vat.OPS:
            return generative_vat.handle(self, req)
        if req["op"].endswith("-environment-query") or req["op"] == "publish-environment-witness":
            from . import environment_store
            return environment_store.handle(self, req)
        if req["op"] == "fork-scoped-client":
            return scoped_store.fork_client(self, req)
        if req["op"] in ("scoped-strategy", "prepare-scoped-strategy", "rebase-scoped-strategy", "prepare-scoped-transport"):
            return scoped_strategy_store.handle(self, req)
        if req["op"] == "scoped-support-menu":
            from . import scoped_supports
            return scoped_supports.query(self, req)
        if req["op"] == "publish-scoped-map-audit":
            from . import scoped_map_audit
            return scoped_map_audit.publish(self, req)
        if req["op"] in ("export-clock-section", "install-clock-section", "align-clock-section"):
            from . import clock_section_transfer
            return clock_section_transfer.handle(self, req)
        if req["op"] in ("publish-section-strategy", "start-section-strategy", "publish-section-interpretation",
                         "refoliate-section-strategy", "admit-section-history"):
            from . import section_strategy
            operations = {"publish-section-strategy": section_strategy.publish, "start-section-strategy": section_strategy.start,
                          "publish-section-interpretation": section_strategy.publish_interpretation,
                          "refoliate-section-strategy": section_strategy.refoliate, "admit-section-history": section_strategy.admit}
            return operations[req["op"]](self, req)
        if req["op"] == "publish-section-repair":
            from . import section_repair
            return section_repair.publish(self, req)
        if req["op"] == "derive-section-view":
            from . import section_attenuation
            return section_attenuation.derive(self, req)
        if req["op"] in ("seal-section-interface", "install-section-interface"):
            from . import section_interface
            return section_interface.handle(self, req)
        if req["op"] == "publish-section-view":
            from . import section_view
            return section_view.publish(self, req)
        if req["op"] == "publish-clock-section":
            from . import clock_section
            return clock_section.publish(self, req)
        if req["op"] == "publish-clock-port":
            from . import clock_port
            return clock_port.publish(self, req)
        if req["op"] == "publish-observation-game":
            from . import observation_arena
            return observation_arena.publish(self, req)
        if req["op"] == "factor-scoped-observations":
            from . import observation_factor
            request_fields(req, ("op", "first", "second", "owner", "origin"), ("consumer",))
            return observation_factor.compare(self, **{k: v for k, v in req.items() if k != "op"})
        if req["op"] in ("publish-scoped-observation", "verify-scoped-observation"):
            from . import scoped_observation
            if req["op"] == "publish-scoped-observation":
                return scoped_observation.publish(self, req)
            return scoped_observation.verify_publication(self, req)
        if req["op"] in ("publish-scoped-observation-join", "verify-scoped-observation-join"):
            from . import scoped_observation_join
            if req["op"] == "publish-scoped-observation-join":
                return scoped_observation_join.publish(self, req)
            return scoped_observation_join.verify_publication(self, req)
        if req["op"] == "step-scoped":
            return scoped_store.step(self, req)
        if req["op"] == "deliver-scoped-ground":
            return scoped_ground.receive(self, req)
        if req["op"] == "settle-scoped-transport":
            return scoped_ground_transport.receive(self, req)
        if req["op"] in ("answer-witness", "answer-fact"):
            return hole_provider.answer(self, req["question"], conversion=req["op"] == "answer-fact")
        if req["op"] == "deliver-fact":
            return conversion_evidence.receive(self, language.decimal_text(nat(req["branch"])), req["reply"])
        if req["op"] == "deliver-witness":
            return guarded_holes.deliver(self, language.decimal_text(nat(req["branch"])), req["reply"])
        with self.transaction(read=req["op"] in ("inspect", "inspect-scoped", "reopen-scoped", "target", "output", "explain", "root-info", "quote", "refine", "trace-slice", "recall-witness", "recall-fact", "recall-callback", "recall-capsule", "recall-flight", "recall-measurement", "recall-field-forecast", "observe-coordinate", "verify-hole-future", "verify-framed-future", "coordinate-observers", "field-history", "conversion-origin", "capsule-origin", "escrow-ledger", "judge-circle-warrant")):
            result = self.dispatch(req)
        if req["op"] == "tick" and result["op"] == "compose-fact":
            return conversion_evidence.complete_local(self, language.decimal_text(nat(req["branch"])), result["question"])
        if req["op"] == "tick" and result["op"] == "compose-witness":
            # The issued local job is durable. Replaying a Candle certificate
            # releases the writer lock and checks the route again at admission.
            return guarded_holes.complete_local(self, language.decimal_text(nat(req["branch"])), result["question"])
        return result


def serve(db_path, world, kernel=None):
    with closing(Store(db_path, world, kernel or language.NativeKernel())) as store:
        for line in sys.stdin:
            try:
                result = {"ok": True, "value": store.turn(json_words.loads(line))}
            except (ValueError, KeyError, TypeError, RecursionError, RuntimeError,
                    sqlite3.Error, OSError, subprocess.SubprocessError) as exc:
                result = {"ok": False, "error": str(exc)}
            print(json_words.dumps(result), flush=True)
