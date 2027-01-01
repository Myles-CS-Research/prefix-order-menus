"""Synthetic prefix counts. No serving measurements or external data."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from random import Random

from exact import apply, cost, cross, omitted, pairs


def prefixes(w):
    return tuple(w[:i] for i in range(len(w) + 1))


def audited(rows, words):
    assert len(rows) == len(set(rows)) == len(words)
    assert all(len(s) == len(w) and set(w) == s for s,w in zip(rows, words))
    union = {p for w in words for p in prefixes(w) if p}
    assert cost(words) == len(union)
    return len(union)


def evaluate(rows, orders, L):
    assert len(orders) == len(rows) and 1 <= len(set(orders)) <= L
    U = frozenset().union(*rows)
    assert all(len(o) == len(U) and set(o) == U for o in orders)
    words = [apply(o,s) for s,o in zip(rows,orders)]
    return audited(rows, words), len(set(orders))


def history(rows, fixed=()):
    # On the given input order, maximize immediate prefix reuse. With no
    # fixed menu, retain the longest usable path and append the rest by ID.
    used, words = {()}, []
    for s in rows:
        if fixed:
            choices = [apply(o,s) for o in fixed]
            w = min(choices, key=lambda u: (-sum(p in used for p in prefixes(u)), u))
        else:
            p = min((p for p in used if set(p) <= s), key=lambda q: (-len(q), q))
            w = p + tuple(sorted(s-set(p)))
        used.update(prefixes(w))
        words.append(w)
    return audited(rows,words)


@dataclass(frozen=True)
class Tree:
    ids: tuple
    core: frozenset
    children: tuple = ()
    weight: int = 0


def join(left,right,core,k):
    assert core <= left.core and core <= right.core and len(core)<k
    return Tree(left.ids+right.ids,core,(left,right),
                left.weight+right.weight+k-len(core))


def agglomerate(rows):
    # Common-intersection agglomeration in He, Section 6.2. Ties use
    # the current list indices. New clusters go to the end.
    k = len(rows[0])
    live = [Tree((i,),s) for i,s in enumerate(rows)]
    while len(live)>1:
        _,i,j = min((-len(live[i].core & live[j].core),i,j)
                    for i,j in combinations(range(len(live)),2))
        a,b = live[i],live[j]
        live.pop(j)
        live.pop(i)
        live.append(join(a,b,a.core & b.core,k))
    words = [None]*len(rows)

    def visit(t,p):
        head = p + tuple(sorted(t.core-set(p)))
        for child in t.children:
            visit(child,head)
        if not t.children:
            words[t.ids[0]] = head

    visit(live[0],())
    audited(rows,words)
    return words


def anchors(rows, words, L):
    n = len(rows)
    d = n//(L+1)
    live = set(range(n))
    picked = []
    owners = {}
    U = frozenset().union(*rows)
    for i,w in enumerate(words):
        for p in prefixes(w):
            owners.setdefault(p,set()).add(i)
    while len(live)>d:
        p = min((p for p,I in owners.items() if len(I & live)>d),
                key=lambda p:(-len(p),p))
        i = min(owners[p] & live)
        picked.append(words[i]+tuple(sorted(U-rows[i])))
        live -= owners[p]
    orders = []
    for w in words:
        p = max((q for q in prefixes(w) if len(owners[q])>d),key=len)
        orders.append(next(o for o in picked if o[:len(p)] == p))
    value,slots = evaluate(rows, orders, L)
    assert value <= max(1,d)*audited(rows,words)
    return value, slots


def from_words(words):
    k = len(words[0])

    def make(ids):
        w = words[ids[0]]
        if len(ids)==1:
            return Tree(ids, frozenset(w))
        d = next(i for i in range(k) if any(words[j][i]!=w[i] for j in ids))
        a = tuple(j for j in ids if words[j][d]==w[d])
        b = tuple(j for j in ids if words[j][d]!=w[d])
        return join(make(a),make(b),frozenset(w[:d]),k)

    tree = make(tuple(range(len(words))))
    assert k+tree.weight == cost(words)
    return tree


def cut(tree,r,k):
    closed = []

    def pending(t):
        if not t.children:
            return t
        a,b = map(pending,t.children)
        parent = join(a,b,t.core,k)
        if parent.weight <= r:
            return parent
        if a.weight < b.weight:
            a,b = b,a
        closed.append(a)
        return b

    closed.append(pending(tree))
    assert max(c.weight for c in closed) <= r
    assert sum(c.weight for c in closed) <= tree.weight
    assert len(closed) <= 1+2*tree.weight//(r+1)
    assert sorted(i for c in closed for i in c.ids) == sorted(tree.ids)
    return closed

def round_menu(rows,words,r,seed,collapse=False):
    # One pre-sampled map on the full universe per level. Use only the
    # realized subset choices, then reconstruct full permutations bottom up.
    k = len(rows[0])
    U = frozenset().union(*rows)
    ref = tuple(sorted(U))
    rng = Random(seed)
    level = r
    colors = {}
    while level:
        colors[level] = {x:(0 if collapse else rng.randrange(32*level)) for x in ref}
        level //= 2
    tree = from_words(words)
    assigned = [None]*len(rows)
    expected = [None]*len(rows)
    masks = {}
    observations = Counter()

    def visit(t,b,D,prefix,path):
        assert t.weight <= b
        if not t.children:
            i, = t.ids
            order = ref
            for level,J in reversed(path):
                keep = {x for x in ref if colors[level][x] in J}
                order = apply(ref,U-keep) + apply(order,keep)
            target = prefix+apply(ref,rows[i] & D)
            assert apply(order,rows[i]) == target
            assigned[i], expected[i] = order,target
            return
        phi = colors[b]
        V = (frozenset().union(*(rows[i] for i in t.ids)) & D)-t.core
        assert len(V)<=2*b
        J = frozenset(phi[x] for x in V)
        masks.setdefault(b,set()).add(J)
        K = {x for x in ref if phi[x] in J}
        Y = len(t.core & D & K)
        observations[b] += Y
        head = apply(ref,(t.core & D)-K)
        for i in t.ids:
            assert head == apply(ref,(rows[i] & D)-K)
            assert len(rows[i] & D & K)<=k-len(t.core)+Y
        for child in t.children:
            pieces = cut(child,b//2,k)
            assert len(pieces)<=4
            for piece in pieces:
                visit(piece,b//2,D & K,prefix+head,path+[(b,J)])

    for piece in cut(tree,r,k):
        visit(piece,r,U,(),[])
    result = evaluate(rows,assigned,2**(64*r))
    assert result[0] == audited(rows,expected)
    if collapse:
        # All retained colors collide. V is nonempty at each fork with
        # D=U. No common symbol is moved to a front block.
        assert set(assigned)=={ref}
    return result, len(masks), sum(observations.values())


def run(name,rows):
    words = agglomerate(rows)
    U = tuple(sorted(frozenset().union(*rows)))
    freq = Counter(x for s in rows for x in s)
    pop = tuple(sorted(U,key=lambda x:(-freq[x],x)))
    n = len(rows)
    fixed = (U,U[::-1])
    first = [evaluate(rows,[o]*n,1)[0] for o in (U,pop)]
    values = [*first, history(rows,fixed), history(rows),cost(words)]
    for L in sorted({1,2,4,8,n}):
        val,used = anchors(rows,words,L)
        if L in (2,4):
            values.extend([val,used])
        if L==n:
            assert val == cost(words)
    print(name, *values)
    return words


def mixed():
    # Six topics on overlapping pools, presented in round-robin order.
    rng = Random(314159)
    cores = [frozenset(rng.sample(range(30),9)) for _ in range(6)]
    rows = tuple(c | frozenset(rng.sample(range(30,45),3))
                 for _ in range(5) for c in cores)
    labels = rng.sample(range(45),45)
    return tuple(frozenset(labels[x] for x in s) for s in rows)


def checks():
    print("batch ID popularity ID+reverse history merge anchors2 slots anchors4 slots")
    cases = [("cross5",cross(5)),("omit7",omitted(7)),("pairs2",pairs(2,6)),
             ("common3",cross(3,True)),("mixed",mixed()),("cross16",cross(16)),("omit32",omitted(32))]
    data = [(name,r,run(name,r)) for name,r in cases]
    print("batch r min sum/32 max max_slots levels collisions zero_color_cost")
    for name,r,w in data[-2:]:
        for budget in (0,4,16,64,256):
            runs = [round_menu(r,w,budget,seed) for seed in range(32)]
            values = [v for (v,_),_,_ in runs]
            bad = round_menu(r,w,budget,0,collapse=True)[0][0]
            print(name,budget,min(values),str(sum(values))+"/32",max(values),
                  max(s for (_,s),_,_ in runs),max(t for _,t,_ in runs),
                  sum(c for _,_,c in runs),bad)


if __name__=="__main__":
    checks()
