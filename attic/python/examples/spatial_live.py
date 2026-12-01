"""Serve one disposable pair of vats whose release fiber can grow from the spatial view."""

import argparse
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import secrets
import sys
from tempfile import TemporaryDirectory
from threading import Lock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import spatial_view, transport_witness as release
from runtime.mesh import Mesh


ANCHOR = "11"
CHILD = release.HISTORY + 1


class ReleaseView:
    def __init__(self, mesh, directory):
        self.mesh = mesh
        self.database = Path(directory) / f"{release.RELEASE}.sqlite"
        self.lock = Lock()
        self.token = secrets.token_urlsafe(32)
        release.prepare(mesh)
        release.refoliate(mesh, 40, release.HISTORY, clock=2)
        carry = mesh.advance(release.RELEASE, release.BUILDER)
        if carry["op"] != "witness-transported":
            raise ValueError(f"expected a local proof transport, received {carry['op']}")

    def action(self, state):
        hole = state["holes"][0]
        at_child = state["proposal"]["current"]["history"] == CHILD
        complete = at_child and hole["status"] == "filled"
        label = "Admit platform 13"
        if at_child:
            label = "Platform 13 admitted" if complete else "Check platform 13"
        return dict(anchor=ANCHOR, label=label, enabled=not complete,
                    revision=str(state["events"][-1]["sequence"]), token=self.token)

    def scene(self):
        with self.lock:
            return self._scene()

    def _scene(self):
        model = spatial_view.read_scene(self.database, branch=release.BUILDER)
        model["live"] = self.action(release.state(self.mesh))
        return model

    def advance(self, pick):
        # The picked anchor names a single authored operation. All clock code,
        # history content, directory paths and vat addresses are chosen here.
        with self.lock:
            state = release.state(self.mesh)
            action = self.action(state)
            if pick != {"anchor": action["anchor"], "revision": action["revision"]}:
                raise ValueError("The selection changed. Reload the current cut.")
            if not action["enabled"]:
                raise ValueError("The new case already has a checked witness.")
            # A clock change or registry offer may already be durable if the
            # last check failed. Resume from the current cut and issued slot.
            if state["proposal"]["current"]["history"] != CHILD:
                release.extend(self.mesh, CHILD)
                release.refoliate(self.mesh, 41, CHILD, clock=2)
            ticket = self.mesh.send_witness(release.RELEASE, release.BUILDER)
            outcome = self.mesh.receive_witness(ticket)
            if outcome["op"] != "witness-filled":
                raise ValueError(f"Registry reply settled as {outcome['op']}. Reload the cut.")
            return self._scene()


class ViewHandler(BaseHTTPRequestHandler):
    def reply(self, status, data, media="application/json"):
        payload = data if isinstance(data, str) else json.dumps(data, allow_nan=False)
        body = payload.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", media + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        self.wfile.write(body)

    def local_host(self):
        return self.headers.get("Host") == self.server.authority

    def do_GET(self):
        if not self.local_host():
            return self.reply(HTTPStatus.FORBIDDEN, {"error": "Use the printed loopback address."})
        if self.path not in ("/", "/scene"):
            return self.reply(HTTPStatus.NOT_FOUND, {"error": "Unknown view."})
        scene = self.server.view.scene()
        if self.path == "/scene":
            return self.reply(HTTPStatus.OK, scene)
        self.reply(HTTPStatus.OK, spatial_view.render_page(scene), "text/html")

    def do_POST(self):
        if self.path != "/advance":
            return self.reply(HTTPStatus.NOT_FOUND, {"error": "Unknown action."})
        if (not self.local_host() or self.headers.get("Origin") != f"http://{self.server.authority}"
                or self.headers.get("X-Vat-Session") != self.server.view.token):
            return self.reply(HTTPStatus.FORBIDDEN, {"error": "Open the action in the local vat view."})
        if self.headers.get_content_type() != "application/json":
            return self.reply(HTTPStatus.UNSUPPORTED_MEDIA_TYPE, {"error": "Expected a JSON selection."})
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if not 0 < length <= 512:
                raise ValueError("Invalid selection length.")
            pick = json.loads(self.rfile.read(length).decode("utf-8"))
        except (ValueError, UnicodeError, RecursionError):
            return self.reply(HTTPStatus.BAD_REQUEST, {"error": "Invalid selection."})
        try:
            scene = self.server.view.advance(pick)
        except (ValueError, RuntimeError, OSError) as error:
            return self.reply(HTTPStatus.CONFLICT, {"error": str(error)})
        self.reply(HTTPStatus.OK, scene)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=0, help="loopback port (default: auto-select)")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="release-view-") as directory:
        with Mesh(release.members_at(directory)) as mesh:
            print("Checking the release proof and carrying it to clock 2…", flush=True)
            view = ReleaseView(mesh, directory)
            with ThreadingHTTPServer(("127.0.0.1", args.port), ViewHandler) as server:
                server.authority = f"127.0.0.1:{server.server_port}"
                server.view = view
                print(f"Open http://{server.authority}/  (Ctrl-C to close the vats)", flush=True)
                try:
                    server.serve_forever()
                except KeyboardInterrupt:
                    pass


if __name__ == "__main__":
    main()
