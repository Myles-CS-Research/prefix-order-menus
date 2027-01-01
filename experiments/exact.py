"""Exhaustive controls from the raw request sets. Python 3.10+, standard library."""
from functools import cache
from itertools import combinations, permutations
from math import inf


def cross(m, common=False):
    a, b = set(range(m)), set(range(m, 2*m))
    tag = {2*m} if common else set()
    return tuple(frozenset(base | {x} | tag) for base, extra in ((a,b),(b,a))
                 for x in sorted(extra))


def pairs(m, k):
    X = frozenset(range(m))
    rows = []
    for i in range(m):
        start = m+i*(k-m+1)
        A = X | frozenset(range(start, start+k-m))
        rows.extend([A, (A-{i}) | {start+k-m}])
    return tuple(rows)


def omitted(n):
    return tuple(frozenset(range(n)) - {x} for x in range(n))


def apply(order, request):
    return tuple(x for x in order if x in request)


def cost(words):
    # Explicitly traverse one shared dictionary. Terminals have no separate cost.
    root, count = {}, 0
    for w in words:
        p = root
        for x in w:
            if x not in p:
                p[x] = {}
                count += 1
            p = p[x]
    return count


def free(R):
    # A state is the actual collection of remaining suffix sets at one node.
    # Choose the next symbol for the first request and the full set of siblings
    # taking the same arc. Recurse on that child and all other requests.
    @cache
    def visit(rows):
        if not rows or not rows[0]:
            return 0
        common = frozenset.intersection(*rows)
        if common:
            # Moving all common symbols to the front is safe. With those
            # vertices removed, coalescing surviving prefixes can only help.
            return len(common)+visit(tuple(r-common for r in rows))
        best = inf
        for x in sorted(rows[0]):
            candidates = [i for i,r in enumerate(rows) if i and x in r]
            for n in range(len(candidates)+1):
                for others in combinations(candidates,n):
                    block = {0,*others}
                    down = tuple(r-{x} for i,r in enumerate(rows) if i in block)
                    side = tuple(r for i,r in enumerate(rows) if i not in block)
                    candidate = 1 + visit(down) + visit(side)
                    best = min(best, candidate)
        return best
    return visit(R)


def one(R):
    # Append x to a partial global order of support P. The new vertices
    # correspond bijectively to distinct intersections with P among rows
    # containing x. Their number is independent of the order inside P.
    U = frozenset().union(*R)
    @cache
    def dp(P):
        if not P:
            return 0, ()
        def option(x):
            prev, pi = dp(P-{x})
            return prev+len({r & P for r in R if x in r}), pi+(x,)
        return min(map(option,P))
    value, pi = dp(U)
    assert cost(apply(pi,r) for r in R) == value
    return value, pi


def two_separate(R):
    return min(one(tuple(r for i,r in enumerate(R) if (mask >> i) & 1))[0] +
               one(tuple(r for i,r in enumerate(R) if not (mask >> i) & 1))[0]
               for mask in range(1 << (len(R)-1)))


def two_omitted(n):
    # All relabelings preserve this batch. Fix the first order and consider
    # all second orders. At each branch pay for still-forced private prefixes.
    # A prefix absent from both words of all other rows is always private.
    R, a = omitted(n), tuple(range(n))
    def prefixes(w):
        return frozenset(w[:i] for i in range(1,len(w)+1))
    first = [prefixes(apply(a,r)) for r in R]
    best = one(R)[0], a, 0
    for b in permutations(a):
        opts = list(zip(first, [prefixes(apply(b,r)) for r in R]))
        freq = {}
        for p,q in opts:
            for item in p|q:
                freq[item] = 1+freq.get(item,0)
        suffix = [0]*(n+1)
        for i in reversed(range(n)):
            suffix[i] = suffix[i+1] + min(sum(freq[x]==1 for x in path) for path in opts[i])
        def search(i, used, mask):
            nonlocal best
            if len(used) + suffix[i] >= best[0]:
                return
            if i==n:
                best = len(used), b, mask
                return
            for bit,path in enumerate(opts[i]):
                search(i+1,used|path,mask|(bit<<i))
        search(0,frozenset(),0)
    value, b, mask = best
    assert cost(apply(b if (mask>>i)&1 else a, r) for i,r in enumerate(R)) == value
    return best


def two_cross(m, common=False):
    R = cross(m,common)
    tag = (2*m,) if common else ()
    p = tuple(range(2*m))
    q = p[m:]+p[:m]
    witnesses = tuple(apply(tag+(p if i<m else q),r) for i,r in enumerate(R))
    value = cost(witnesses)
    assert value == free(R)
    return value


def field_orders():
    # Six new rows following the disjoint-group pattern of Liu et al.,
    # MLSys 2025, Sec. 3.2. Each repeated symbol belongs to one column.
    # All other symbols are fresh. A field order cannot inspect the value.
    table = tuple(tuple(j if j == i//2 else 3+3*i+j for j in range(3))
                  for i in range(6))
    R = tuple(map(frozenset,table))
    field_cost = min(cost(tuple(row[j] for j in pi) for row in table)
                     for pi in permutations(range(3)))
    # No two rows share two symbols. Each distinct symbol must appear at a
    # node, so the union size gives a lower bound of 15, attained by ID order.
    U = sorted(frozenset().union(*R))
    value_cost = cost(apply(U,r) for r in R)
    from itertools import product
    brute = min(cost(ws) for ws in product(*(permutations(row) for row in table)))
    assert (field_cost,value_cost,brute,free(R),len(U)) == (17,15,15,15,15)
    return field_cost,value_cost,brute


def check_small():
    # Validate the solvers without assuming any structural reductions.
    for n in (3,4):
        for k in range(1,n):
            rows = tuple(map(frozenset,combinations(range(n),k)))
            for mask in range(1,1<<len(rows)):
                R = tuple(x for i,x in enumerate(rows) if (mask>>i)&1)
                from itertools import product
                brute_free = min(cost(W) for W in product(*(permutations(r) for r in R)))
                brute_one = min(cost(apply(o,r) for r in R) for o in permutations(range(n)))
                assert (free(R),one(R)[0]) == (brute_free,brute_one)


if __name__ == "__main__":
    print('three fields, column order, value order, free',*field_orders())
    check_small()
    print("Passed all nonempty uniform families with 1 <= k < n for n = 3, 4.")
    for m in range(2,6):
        R=cross(m)
        values=free(R),one(R)[0],two_cross(m)
        assert values == (4*m,m*m+3*m-1,4*m)
        print("cross",m,"free, one, two",*values)
    R=cross(3,True)
    values = free(R),one(R)[0],two_cross(3,True),two_separate(R)
    assert values==(13,18,13,14)
    print("common symbol, free, one, two, separate", *values)
    R = pairs(2,6)
    # The two rows in each pair share their first k-1 symbols by construction.
    orders = []
    for a,b in (R[:2], R[2:]):
        core = tuple(sorted(a & b))
        orders.append(core + tuple(sorted(a ^ b)) + tuple(sorted(frozenset().union(*R)-(a|b))))
    hit = cost(apply(orders[i//2],r) for i,r in enumerate(R))
    values = free(R),one(R)[0],hit
    print("two pairs k=6, free, one, two",*values)
    assert values[0] == values[2] < values[1]
    assert all(free(T) == one(T)[0] for T in combinations(R,3))
    for n in range(4,8):
        R=omitted(n)
        two,b,mask=two_omitted(n)
        print("omit",n,"free, one, two",free(R),one(R)[0],two,"second",b,"mask",mask)
    assert (free(R),one(R)[0],two)==(20,27,21)
