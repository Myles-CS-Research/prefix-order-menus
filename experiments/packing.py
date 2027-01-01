"""A scaled combinatorial test of the packing step. No asymptotic inference."""
from itertools import combinations, product

from exact import apply, cost


def pack():
    # Use a smaller public pool and shorter suffixes than the proof.
    # There are two positions and each admits C(12,3) possible suffix sets.
    P = frozenset(range(12))
    tails = tuple(map(frozenset,combinations(sorted(P),3)))
    tests = tuple(product(tails,repeat=2))
    weights = [1]*len(tests)
    petals = []
    for _ in range(8):
        unused = set(P)
        for _ in range(2):
            live = [(j,S) for j,F in enumerate(tests) for S in F]
            old = sum(weights)
            current = 2*old
            picked = []
            for _ in range(2):
                hist = [0]*len(P)
                for j,S in live:
                    for x in S:
                        hist[x] += weights[j]
                nxt, x = min((hist[x],x) for x in unused)
                assert 2*nxt <= current
                picked.append(x)
                unused.remove(x)
                live = [(j,S) for j,S in live if x in S]
                current = nxt
            petals.append(frozenset(picked))
            hits = {j for j,_ in live}
            assert 2*sum(weights[j] for j in hits) <= old
            for j in hits:
                weights[j] *= 2
            assert sum(weights) <= 2*old
    return P,tests,weights,petals


def check():
    P,tests,weights,petals = pack()
    # Recompute against every possible pair of tails, with no weights.
    def score(F,family):
        return sum(p <= F[0] or p <= F[1] for p in family)
    counts = [score(F,petals) for F in tests]
    assert all(w == 1 << c for c,w in zip(counts,weights))
    worst = max(counts)
    F = tests[counts.index(worst)]
    naive = [frozenset((0,1)),frozenset((2,3))]*8
    assert max(score(Q,naive) for Q in tests) == len(naive)
    print("tests",len(tests),"max hits",worst,"of",len(petals),"repeating",len(naive))
    print("petals",*(tuple(sorted(p)) for p in petals))
    print("maximizing tails",*(tuple(sorted(S)) for S in F))

    # In this reduced example each request has 6 tags, 8 core public symbols
    # and a petal of size 2. At depths 15 and 16 it has >=9 public symbols.
    # A missed petal has a symbol among the first 9 public symbols in either
    # order. Check all possible depth-15/16 symbol sets that contain a petal
    # symbol, even those not realized by any of the chosen orders.
    rows = []
    for i in range(8):
        a,b = petals[2*i:2*i+2]
        assert len(a)==len(b)==2 and not a & b
        tags = frozenset(range(12+6*i,18+6*i))
        core = tags | (P-a-b)
        rows.extend((core|a,core|b))
    checked = 0
    for i,s in enumerate(rows):
        for d in (15,16):
            for v in combinations(sorted(s),d):
                v = frozenset(v)
                assert len(v & P) >= 9 and v-P
                if v & petals[i]:
                    assert [j for j,r in enumerate(rows) if v <= r] == [i]
                    checked += 1
    # Materialize two full permutations for one worst test. Place all tags
    # first to give the fewest public symbols possible at each depth.
    U = frozenset().union(*rows)
    orders = [tuple(sorted(U-P)+sorted(P-S)+sorted(S)) for S in F]
    for o,S in zip(orders,F):
        assert set(apply(o,P)[-3:])==S and frozenset(o)==U and len(o)==len(U)
    words = [apply(orders[int(p <= F[1])],r) for p,r in zip(petals,rows)]
    charged = set()
    for p,w in zip(petals,words):
        if not (p <= F[0] or p <= F[1]):
            for d in (15,16):
                assert p & set(w[:d])
                charged.add(w[:d])
    assert len(charged)==2*(len(rows)-worst) and len(charged)<=cost(words)
    print("identifying sets",checked,"charged",len(charged),"witness cost",cost(words))


if __name__=="__main__":
    check()
