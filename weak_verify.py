#!/usr/bin/env python3
"""Exhaustive capsule verifier for one unpaid weak block W=2413."""

from collections import deque

W = {1, 2, 3, 4}
L, R, G, Z = 0, 5, 6, 7
I = {(0, 2), (2, 4), (1, 4), (1, 3), (3, 5)}
T = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)}


def edge(x, y):
    return min(x,y), max(x,y)


def canon(p):
    return tuple(x for i, x in enumerate(p) if not (x == G and i and p[i-1] == G))


def flips(p):
    h = p[0]
    for k in range(1, len(p)):
        yield p[k-1], p[k], canon(p[:k][::-1] + p[k:])
    for j in range(len(p)-1):
        if p[j] == G:
            yield G, G, canon(p[:j+1][::-1] + p[j:])


def names(a):
    if L in a:
        return L
    if R in a:
        return R
    raise AssertionError(a)


def outside_packet(p):
    i = next(i for i, x in enumerate(p) if x in W)
    return i > 0 and set(p[i:i+4]) == W and set((p[i-1],p[i+4])) == {L,R}


def verify():
    start = ((G,L,2,4,1,3,R,G,Z), (), 0, 0, False)
    goal = (G,L,1,2,3,4,R,G,Z)
    q = deque((start,))
    visited = {start}
    accepted = set()

    while q:
        p, active, left, right, bad = q.popleft()
        if p == goal:
            accepted.add((active,left,right,bad))
        h = p[0]
        for x,y,b in flips(p):
            prev, new = edge(x,y), edge(h,y)
            if (x in W or y in W) and prev not in I - T:
                continue
            if (h in W or y in W) and new not in T - I:
                continue
            a1,l1,r1,bad1=active,left,right,bad
            if h not in W and x in W:
                gate = (names(prev), "I") if y not in W else (names(new), "T")
                bad1 |= bool(active)
                a1=gate
            elif h in W and x not in W:
                gate = (names(prev), "I") if y in W else (names(new), "T")
                if not active or active[0] != gate[0] or active[1] == gate[1]:
                    bad1=True
                if gate[0]==L:
                    l1+=1
                else:
                    r1+=1
                bad1 |= l1>1 or r1>1
                a1=()
            if b[0] not in W:
                bad1 |= not outside_packet(b)
            elif not a1:
                bad1=True
            elif a1[1]=="I":
                bad1 |= set(b[:4]) != W
            else:
                bad1 |= set(b[:5]) != W | {a1[0]}
            # Bad histories do not need an unbounded counter; accepting BAD
            # would invalidate the local lemma, regardless of how many visits.
            if bad1:
                l1,r1=min(l1,2),min(r1,2)
            v=(b,a1,l1,r1,bad1)
            if v not in visited:
                q.append(v)
                visited.add(v)

    print("weak atlas states:",len(visited),"terminal cases:",sorted(accepted))
    assert accepted == {((),1,0,False),((),0,1,False),((),1,1,False)}
    print("WEAK CAPSULE CERTIFICATE VERIFIED.")

if __name__ == "__main__":
    verify()
