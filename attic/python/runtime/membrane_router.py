"""Move durable read cursors and proposals between cooperating vat members."""
from calculus.notation import fields, nat


class MembraneRoutes:
    def open_membrane(self, world, branch, root, target, child):
        for word in (world, branch, root, target, child):
            nat(word)
        source = self._send(world, {"op": "root-info", "root": root})
        if (not source or source.get("kind") != "membrane-source"
                or source.get("source") != dict(world=world, branch=branch, root=root)):
            raise ValueError("source member did not publish the addressed membrane")
        return self._send(target, {"op": "install-membrane", "branch": child, "image": source})

    def _membrane_image(self, world, branch, root):
        for word in (world, branch, root):
            nat(word)
        image = self._send(world, {"op": "seal-membrane", "branch": branch, "root": root})
        if ((image.get("world"), image.get("branch"), image.get("root")) != (world, branch, root)
                or image.get("kind") != "membrane"):
            raise ValueError("source member returned another membrane checkpoint")
        return image

    def carry_membrane(self, world, branch, root, target, child):
        return self._send(nat(target), {"op": "install-membrane", "branch": nat(child),
                                        "image": self._membrane_image(world, branch, root)})

    def _channel_offer(self, world, branch, index):
        for word in (world, branch, index):
            nat(word)
        request = self._send(world, {"op": "membrane-question", "branch": branch, "index": index})
        question = request["question"]
        if (question["caller"], question["branch"]) != (world, branch) or request["op"] != "read-channel":
            raise ValueError("membrane issued a subscription for another branch")
        offer = self._send(question["world"], request)
        if offer.get("question") != question or offer.get("ticket") != request["ticket"]:
            raise ValueError("channel owner returned an unrelated subscription")
        return offer

    def poll_membrane(self, world, branch, index):
        """Contact the real upstream and consume at most its next published generation."""
        offer = self._channel_offer(world, branch, index)
        return self._send(world, {"op": "deliver-membrane", "branch": branch, "index": index, "offer": offer})

    def send_membrane(self, world, branch, index):
        """Leave an issued generation at the producer until the receiver resumes."""
        offer = self._channel_offer(world, branch, index)
        status = "caught-up" if offer["status"] == "caught-up" else "issued"
        return dict(status=status, index=index, question=offer["question"],
                    ticket=offer["ticket"], generation=offer["generation"])

    def receive_membrane(self, ticket):
        """Recover the issuer's own saved generation and check the current binding."""
        fields(ticket, ["status", "index", "question", "ticket", "generation"])
        if ticket["status"] != "issued":
            raise ValueError("a caught-up channel has no new issued generation")
        q = fields(ticket["question"], ["caller", "branch", "slot", "world", "channel", "method", "arg"])
        offer = self._send(nat(q["world"]), {"op": "recall-channel", "question": q,
                                            "generation": nat(ticket["generation"])})
        if not offer or offer["question"] != q or offer["ticket"] != nat(ticket["ticket"]):
            raise ValueError("membrane generation differs from its issuing vat's record")
        return self._send(nat(q["caller"]), {"op": "deliver-membrane", "branch": nat(q["branch"]),
                                              "index": nat(ticket["index"]), "offer": offer})

    def _return_turn(self, world, branch, root, target, owner, source_root, options):
        for word in (target, owner, source_root):
            nat(word)
        image = self._membrane_image(world, branch, root)
        if image["source"] != dict(world=target, branch=owner, root=source_root) or target == world:
            raise ValueError("returned membrane does not address its separate origin custodian")
        self._send(target, {"op": "import-membrane-proposal", "image": image})
        return self._send(target, {"op": "accept-membrane-return", "branch": owner, "root": source_root,
                                   "candidate": {"world": world, "root": root}, **options})

    def return_membrane(self, world, branch, root, target, owner, source_root, *, generation=None):
        """Enact this pinned candidate using the writer generation carried by its request."""
        options = {} if generation is None else {"generation": nat(generation)}
        return self._return_turn(world, branch, root, target, owner, source_root, options)

    def delegate_membrane_return(self, world, branch, root, target, owner, source_root,
                                 to_world, to_branch, *, generation):
        """Move this sender's writer claim at the origin; the pinned residual can still be read."""
        if nat(to_world) == target or to_world not in self.members:
            raise ValueError("the next membrane writer must belong to another configured vat")
        options = {"generation": nat(generation), "delegate": {"world": to_world, "branch": nat(to_branch)}}
        return self._return_turn(world, branch, root, target, owner, source_root, options)
