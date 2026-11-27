"""Run an open Town instrument against pinned observations in a separate Lab store."""

import argparse
import json
from pathlib import Path
import selectors
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TOWN = 10
LAB = 20


class Custodian:
    """One independently restartable world. Only protocol messages cross its pipes."""

    def __init__(self, db, world):
        self.db = Path(db).resolve()
        self.world = world
        self.process = None

    def start(self):
        if self.process is not None:
            raise RuntimeError("custodian already running")
        self.db.parent.mkdir(parents=True, exist_ok=True)
        self.process = subprocess.Popen(
            [sys.executable, "-B", str(ROOT / "runtime/vat.py"), "--store", str(self.db),
             "--world", str(self.world)],
            cwd=self.db.parent, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, encoding="utf-8",
        )
        return self

    @property
    def pid(self):
        return self.process.pid

    def send(self, op, **fields):
        packet = json.dumps({"op": op, **fields}, allow_nan=False)
        proc = self.process
        proc.stdin.write(packet + "\n")
        proc.stdin.flush()
        with selectors.DefaultSelector() as selector:
            selector.register(proc.stdout, selectors.EVENT_READ)
            if not selector.select(60):
                raise TimeoutError(f"world {self.world} did not answer {op}")
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError(f"world {self.world} exited during {op} ({proc.poll()})")
        return json.loads(line)

    def call(self, op, **fields):
        reply = self.send(op, **fields)
        if not reply["ok"]:
            raise RuntimeError(f"{op} refused at world {self.world}: {reply['error']}")
        return reply["value"]

    def crash(self):
        if self.process is not None:
            self.process.kill()
            self.close()

    def close(self):
        if self.process is not None:
            try:
                self.process.stdin.close()
                self.process.wait(timeout=10)
            finally:
                if self.process.poll() is None:
                    self.process.kill()
                    self.process.wait()
                self.process.stdout.close()
                self.process = None

    def __enter__(self):
        return self.start()

    def __exit__(self, *_):
        self.close()


def field(row, name):
    return {"field": [row, name]}


def instrument():
    # Lab's first answer introduces the sensor. A recipient chooses how that
    # observation should determine the next query; no sensor ID is built in.
    return [
        {"ask": {"world": LAB, "root": 7, "method": 3, "arg": 13}},
        {"ask": {"world": field(0, "world"), "root": {"add": [field(0, "root"), 1]},
                 "method": 4, "arg": {"param": "select"}}},
        {"put": {"key": field(0, "answer"), "version": 0, "value": field(1, "answer"),
                 "cite": [0, 1]}},
    ]


def publish(lab):
    lab.call("publish", root=7, entries=[[3, 13, 41]])
    lab.call("publish", root=8, entries=[[4, 41, 1], [4, 42, 0]])


def origins_own_sensor():
    return {"if": [{"eq": [field(0, "world"), LAB]}, field(0, "answer"), 0]}


def run(directory):
    sys.path.insert(0, str(ROOT))
    from runtime.mesh import Mesh, local_member

    dbs = {world: directory / name / "world.db" for world, name in ((TOWN, "town"), (LAB, "lab"))}
    for db in dbs.values():
        db.parent.mkdir(parents=True, exist_ok=True)
    with Custodian(dbs[LAB], LAB) as lab:
        publish(lab)

    with Mesh({world: local_member(world, db) for world, db in dbs.items()}) as mesh:
        def town(op, **fields):
            return mesh.invoke(TOWN, {"op": op, **fields})

        town("start", branch=1, program=instrument())
        first = mesh.advance(TOWN, 1)["statement"]
        missing = mesh.advance(TOWN, 1)
        print(f"Lab introduced sensor {first[-1]}. Town is waiting for {missing['params']}.")

        for child, selector in ((2, origins_own_sensor()), (3, {"add": [field(0, "answer"), 1]})):
            town("fork", branch=1, child=child)
            town("fill", branch=child, bindings={"select": selector})
            query = mesh.advance(TOWN, child)["question"]
            mesh.advance(TOWN, child)
            edit = town("inspect", branch=child)["objects"][0]
            print(f"Child {child} asked about sensor {query[-1]} at Lab root {query[4]}. "
                  f"Town stored {edit['value']} with {len(edit['citations'])} cited statements.")
        print("Parent still has the open form:", mesh.advance(TOWN, 1))

    # The two custodians can explain a committed edit on independent restarts.
    with Custodian(dbs[TOWN], TOWN) as town_owner:
        reading = town_owner.call("inspect", branch=2)["objects"][0]["citations"][-1]
    with Custodian(dbs[LAB], LAB) as lab:
        if lab.call("explain", question=reading[:-1]) != reading:
            raise RuntimeError("Town's cited reading does not match Lab's archived statement")
    print("Reopened Town's cited edit and Lab's matching statement independently.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="keep the two stores in a new directory")
    args = parser.parse_args()
    if args.out is None:
        with TemporaryDirectory() as directory:
            run(Path(directory))
    else:
        args.out.mkdir(parents=True, exist_ok=False)
        run(args.out)
