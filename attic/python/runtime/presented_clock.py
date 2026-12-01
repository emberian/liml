"""Which readings respect a presentation of clocks acting on finite occurrences?

Positive and negative letters are a generator and its inverse, indexed from
one. Words run in chronological order. A relation may be used at any point
inside a route. A certificate records precisely that context on both sides.
"""
from collections import deque

from calculus.notation import fields, nat, sequence


def _word(letters, count):
    word = sequence(letters, "clock word")
    if any(type(x) is not int or not 1 <= abs(x) <= count for x in word):
        raise ValueError("clock word refers to an unknown signed generator")
    return tuple(word)


def letter_code(letter):
    return 2 * (abs(letter) - 1) + int(letter < 0)


class PresentedClock:
    def __init__(self, size, generators, equations):
        self.size = nat(size)
        self.moves = {}
        for g, table in enumerate(sequence(generators, "clock generators"), 1):
            values = [nat(x) for x in sequence(table, "clock action")]
            if sorted(values) != list(range(self.size)):
                raise ValueError("a clock action must permute every occurrence")
            back = [0] * self.size
            for i, j in enumerate(values):
                back[j] = i
            self.moves[g], self.moves[-g] = values, back
        self.letters = len(generators)
        self.relations = []
        for eq in sequence(equations, "clock equations"):
            lhs, rhs = sequence(eq, "two sides of a clock equation", 2)
            self.relations.append((_word(lhs, self.letters), _word(rhs, self.letters)))
        self.forest = [[] for _ in range(self.size)]
        self.reasons = []
        self.proof_rows = []
        self.classes = self._congruence()

    def point(self, x):
        if nat(x) >= self.size:
            raise ValueError("clock position outside its occurrence table")
        return x

    def follow(self, x, word):
        x = self.point(x)
        for g in word:
            x = self.moves[g][x]
        return x

    def _congruence(self):
        parent, weight = list(range(self.size)), [1] * self.size
        edges, todo = [], deque()
        def root(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def join(x, y, why):
            l, r = root(x), root(y)
            if l == r:
                return
            if weight[l] < weight[r]:
                l, r = r, l
            parent[r] = l
            weight[l] += weight[r]
            e = len(edges)
            edges.append((x, y))
            self.reasons.append(why)
            kind, a, b = why
            wire = [0, a, b] if kind == "equation" else [1, a, letter_code(b)]
            self.proof_rows.append([x, y, *wire])
            self.forest[x].append((y, e, False))
            self.forest[y].append((x, e, True))
            todo.append(e)

        for i, (lhs, rhs) in enumerate(self.relations):
            for x in range(self.size):
                join(self.follow(x, lhs), self.follow(x, rhs), ("equation", i, x))
        # The stored forest spans each class. Closing just its edges under
        # both orientations of each action closes every chain in the class.
        while todo:
            e = todo.popleft()
            x, y = edges[e]
            for letter, table in self.moves.items():
                join(table[x], table[y], ("suffix", e, letter))
        least = {}
        return [least.setdefault(root(i), i) for i in range(self.size)]

    def certificate(self):
        return {"classes": self.classes.copy(), "edges": [r.copy() for r in self.proof_rows]}

    def partition_packet(self, certificate):
        """Frame the actual permutations, written words and offered derivation for CakeML."""
        def append_list(values):
            words.append(len(values))
            words.extend(values)
        words = [1, self.size, self.letters]
        for g in range(1, self.letters + 1):
            append_list(self.moves[g])
        words.append(len(self.relations))
        for left, right in self.relations:
            for word in (left, right):
                append_list([letter_code(g) for g in word])
        append_list(certificate["classes"])
        words.append(len(certificate["edges"]))
        for edge in certificate["edges"]:
            append_list(edge)
        return words

    def check_partition(self, certificate):
        """Check one candidate without using the synthesized forest or class map."""
        fields(certificate, ["classes", "edges"])
        classes = [self.point(x) for x in sequence(certificate["classes"], "clock classes")]
        if len(classes) != self.size:
            return False
        joined = list(range(self.size))
        rows = []
        def rep(x):
            while joined[x] != x:
                joined[x] = joined[joined[x]]
                x = joined[x]
            return x
        for row in sequence(certificate["edges"], "clock proof edges"):
            x, y, tag, a, b = (nat(k) for k in sequence(row, "clock proof edge", 5))
            if x >= self.size or y >= self.size or classes[x] != classes[y]:
                return False
            if tag == 0 and a < len(self.relations) and b < self.size:
                lhs, rhs = self.relations[a]
                actual = self.follow(b, lhs), self.follow(b, rhs)
            elif tag == 1 and a < len(rows) and b < 2 * self.letters:
                letter = (-1 if b % 2 else 1) * (1 + b // 2)
                u, v = rows[a]
                actual = self.moves[letter][u], self.moves[letter][v]
            else:
                return False
            if actual != (x, y):
                return False
            joined[rep(x)] = rep(y)
            rows.append(actual)
        for x, c in enumerate(classes):
            if c > x or classes[c] != c or rep(c) != rep(x):
                return False
            if any(classes[m[x]] != classes[m[c]] for m in self.moves.values()):
                return False
            if any(classes[self.follow(x, u)] != classes[self.follow(x, v)] for u, v in self.relations):
                return False
        return True

    def _cell(self, e, reverse):
        suffix = []
        kind, a, b = self.reasons[e]
        while kind == "suffix":
            suffix.append(b)
            kind, a, b = self.reasons[a]
        return {"relation": a, "pivot": b, "suffix": suffix[::-1], "reverse": reverse}

    def explain(self, x, y):
        """None means distinct classes. An empty proof witnesses reflexivity."""
        self.point(x)
        self.point(y)
        if self.classes[x] != self.classes[y]:
            return None
        parent = {x: None}
        todo = [x]
        while y not in parent:
            here = todo.pop()
            for there, e, reverse in self.forest[here]:
                if there not in parent:
                    parent[there] = here, e, reverse
                    todo.append(there)
        cells = []
        while y != x:
            y, e, reverse = parent[y]
            cells.append(self._cell(e, reverse))
        return cells[::-1]

    def endpoints(self, cell):
        fields(cell, ["relation", "pivot", "suffix", "reverse"])
        i = nat(cell["relation"])
        if i >= len(self.relations) or type(cell["reverse"]) is not bool:
            raise ValueError("invalid equation witness")
        x, tail = self.point(cell["pivot"]), _word(cell["suffix"], self.letters)
        lhs, rhs = self.relations[i]
        a, b = self.follow(self.follow(x, lhs), tail), self.follow(self.follow(x, rhs), tail)
        return (b, a) if cell["reverse"] else (a, b)

    def verify(self, x, y, proof):
        """Replay against the written equations and actions, independently of the forest."""
        x, y = self.point(x), self.point(y)
        for cell in sequence(proof, "clock equality proof"):
            a, b = self.endpoints(cell)
            if x != a:
                return False
            x = b
        return x == y


def comparison(old, new, inclusion, images):
    """Test descent on classes and naturality of each named clock program.

    A path through a declared relation may close a square even when its two
    physical endpoints differ. Record the first separating square at each level.
    """
    if len(inclusion) != old.size or len(images) != old.letters:
        raise ValueError("clock port must interpret every original position and forward generator")
    mapping = [new.point(x) for x in inclusion]
    words = [_word(word, new.letters) for word in images]
    class_failure = point_failure = quotient_failure = None
    for x, cx in enumerate(old.classes):
        if new.classes[mapping[x]] != new.classes[mapping[cx]]:
            class_failure = [cx, x]
            break
    for letter, word in enumerate(words, 1):
        for x in range(old.size):
            a = mapping[old.moves[letter][x]]
            b = new.follow(mapping[x], word)
            if a != b and point_failure is None:
                point_failure = {"generator": letter, "position": x, "before_then_carry": a, "carry_then_after": b}
            if new.classes[a] != new.classes[b] and quotient_failure is None:
                quotient_failure = {"generator": letter, "position": x, "before_then_carry": a, "carry_then_after": b}
    return {"class_failure": class_failure, "physical_square": point_failure, "observable_square": quotient_failure}


def extension(old, new, inclusion, truth):
    """Classify all total Boolean readings on new extending the old reading."""
    if len(inclusion) != old.size or len(truth) != old.size or any(type(b) is not bool for b in truth):
        raise ValueError("every original occurrence needs an image and a Boolean reading")
    for x in inclusion:
        new.point(x)
    for x, c in enumerate(old.classes):
        if truth[c] != truth[x]:
            return {"status": "old-conflict", "positions": [c, x], "proof": old.explain(c, x)}
    fixed = {}
    for x, y in enumerate(inclusion):
        c = new.classes[y]
        prior = fixed.setdefault(c, x)
        if truth[prior] != truth[x]:
            return {"status": "new-conflict", "positions": [prior, x], "images": [inclusion[prior], y],
                    "proof": new.explain(inclusion[prior], y)}
    return {"status": "extends", "fixed": [[c, truth[x]] for c, x in sorted(fixed.items())],
            "free": sorted(set(new.classes) - fixed.keys())}
