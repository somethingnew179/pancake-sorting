#!/usr/bin/env python3
"""Independent verifier for the finite strong-block lemma in the 14/13 proof.

Representation: keep all edges incident to a strong pancake (1..9).
At an outside head, allow all orientations and orders of protected packets.
At an inside head, maintain the actual order (after ignoring external isolated
pancakes). All enlargements are relaxations; a NO is the needed certificate.
"""
from functools import lru_cache
from itertools import permutations, product

Q = (1, 3, 6, 2, 5, 8, 4, 7, 9)
strong = set(Q)
ghosts = tuple(range(100, 104))


def edge(a, b):
    return tuple(sorted((a, b)))


def links(seq):
    return frozenset(edge(x, y) for x, y in zip(seq, seq[1:]))


def verify(left, right, required, budget):
    I = links((0 if left else -1, *Q, 10 if right else 11))
    T = links(tuple(range(11)))
    canonical = I | T
    locked = I & T
    exterior = sorted({v for e in canonical for v in e if v not in strong} | set(ghosts))
    want = tuple(sorted(required))
    cnt = 0

    def go(E, order, cost, visits):
        involved = set(v for e in E for v in e)
        visits = visits | ({order[0]} if order else set())
        # A noncanonical protected edge is a temporary edge and must die.
        remaining = sum((a in strong) + (b in strong) for a, b in E - canonical)
        if cost + remaining > budget:
            return False
        # Canonicalize unnamed exterior labels by their incident strong labels.
        signature = {x: tuple(sorted(v for e in E if x in e for v in e if v != x))
                     for x in ghosts}
        active = sorted((x for x in ghosts if x in involved),
                        key=lambda x: (signature[x], x))
        renaming = dict(zip(active, ghosts))
        def r(v):
            return renaming.get(v, v)
        En = frozenset(edge(r(a), r(b)) for a, b in E)
        On = tuple(map(r, order))
        return visit(tuple(sorted(En)), On, cost, tuple(sorted(visits & set(want))))

    @lru_cache(None)
    def visit(EE, order, cost, visits):
        nonlocal cnt
        cnt += 1
        E = frozenset(EE)
        if E == T and not order and visits == want:
            return True

        neighbors = {}
        for a, b in E:
            neighbors.setdefault(a, []).append(b)
            neighbors.setdefault(b, []).append(a)
        if any(len(neighbors.get(a, ())) != (1 if order and order[0] == a else 2) for a in strong):
            return False
        if any(len(q) > 2 for q in neighbors.values()):
            return False
        covered = set()
        packets = []
        for a in sorted(neighbors):
            if a in covered or len(neighbors[a]) != 1:
                continue
            path = []
            prev = None
            while a is not None:
                if a in covered:
                    return False
                covered.add(a)
                path.append(a)
                nxt = [b for b in neighbors[a] if b != prev]
                prev, a = a, (nxt[0] if nxt else None)
            packets.append(tuple(path))
        if len(covered) != len(neighbors):  # would contain a protected cycle
            return False

        def moves(a):
            h = a[0]

            def use(x, y, old, through):
                new = edge(h, y)
                if old in locked:
                    return False
                E1 = set(E)
                plus = 0
                if old:
                    E1.remove(old)
                    plus += ((x in strong) + (y in strong)) * (1-(old in I)+(old in T))
                if h in strong or y in strong:
                    if new in E1:
                        return False
                    E1.add(new)
                    plus += ((h in strong) + (y in strong)) * (1-(new in T)+(new in I))
                if E == E1:
                    return False
                b = ()
                if x in strong:
                    pp = a[:through+1][::-1] + a[through+1:]
                    included = {z for kl in E1 for z in kl}
                    b = tuple(z for z in pp if z in included)
                return go(frozenset(E1), b, cost+plus, set(visits))

            # A protected cut is between consecutive preserved labels.
            for i in range(1, len(a)-1):
                x, y = a[i], a[i+1]
                old = edge(x, y)
                if old in E and use(x, y, old, i):
                    return True

            # An exterior-exterior cut can only create a protected edge
            # when the old head is strong. The new head is then exterior.
            if h in strong:
                for y in exterior:
                    if len(neighbors.get(y, ())) > 1:
                        continue
                    if y in a and a[a.index(y)-1] in strong:
                        continue
                    if use(ghosts[-1], y, None, None):
                        return True
            return False

        if order:
            return moves(order)

        singletons = [a for a in exterior if a not in neighbors]
        for perm in permutations(packets):
            for ls in product(*[(p, p[::-1]) for p in perm]):
                a = sum(ls, ())
                if a and moves(a):
                    return True
                for h in singletons:
                    if moves((h, *a)):
                        return True
        return False

    result = go(I, (), 0, set())
    print(left, right, required, budget, result, cnt, flush=True)
    return result


if __name__ == "__main__":
    for left, right in product((False, True), repeat=2):
        assert not verify(left, right, (), 0)
    for right in (False, True):
        assert not verify(True, right, (1,), 2)
    for left in (False, True):
        assert not verify(left, True, (9,), 2)
    assert not verify(True, True, (1,9), 4)
    print("ALL NINE REQUIRED NO CERTIFICATES VERIFIED.")
