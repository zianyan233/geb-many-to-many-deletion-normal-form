"""Finite regression; direct set blocking, all batch transitions, all fixed menus."""
from itertools import product


def sub(mask):
    u = mask
    while u:
        yield u
        u = (u - 1) & mask
    yield 0


def bits(u):
    while u:
        x = u & -u
        yield x
        u -= x


def require(cond, label):
    if not cond:
        raise AssertionError(label)


def rules():
    # Every contracting choice table on three labelled items, not just rankings.
    for f in product(*(sub(u) for u in range(8))):
        if all((f[v] & u) | f[u] == f[u] and
               (f[v] & ~u or f[u] == f[v])
               for v in range(8) for u in sub(v)):
            yield f


def willingness(f, full):
    return [sum(x for x in bits(full) if f[p | x] & x)
            for p in range(full + 1)]


def outcomes(u, c, d):
    return {s for s in sub(u) if s == c[s] == d[s] and
            not any(z and (c[s | z] & d[s | z] & z) == z for z in sub(u ^ s))}


def dag(n, sides):
    # Compute all arcs by enumerating accepted rosters. Repeated sink removal
    # detects cycles independently of the two stable endpoint picks.
    arcs = {x: 0 for x in bits(n)}
    for f, w, ids in sides:
        for h in sub(n):
            if h == f[h]:
                for x in bits(n & ~w[h]):
                    arcs[x] |= sum(y for y in bits(h) if ids[x] == ids[y])
    while n:
        sinks = sum(x for x in bits(n) if not arcs[x] & n)
        if not sinks:
            return False
        n ^= sinks
    return True


def audit(c, d, left, right):
    full = len(c) - 1
    wc, wd = willingness(c, full), willingness(d, full)
    t = [wc[d[u]] & wd[c[u]] for u in range(full + 1)]
    stable = outcomes(full, c, d)
    require(stable, 'existence')
    cuts = {}
    for a, b in product(stable, repeat=2):
        if c[a | b] == a and d[a | b] == b:
            v = wc[b] & wd[a]
            require((c[v], d[v]) == (a, b), 'recover endpoints')
            cuts[v] = {s for s in stable if c[a | s] == a and d[b | s] == b}
    fixed = {v for v in sub(full) if t[v] == v}
    require(fixed == set(cuts), 'fixed menu classification')
    for v in fixed:
        require(outcomes(v, c, d) == cuts[v], 'relative interval')
    for v in sub(full):
        if not t[v] & ~v:
            require(all(not t[v] & ~t[v | r] for r in sub(full ^ v)), 'test bound')
    todo, seen, terminal = [full], set(), set()
    while todo:
        u = todo.pop()
        if u in seen:
            continue
        seen.add(u)
        require(not t[u] & ~u, 'no reentry')
        require(outcomes(u, c, d) == stable, 'preservation')
        if t[u] == u:
            terminal.add(u)
        todo.extend(u ^ z for z in sub(u ^ t[u]) if z)
    want_b = want_s = 0
    for s in stable:
        want_b |= wc[s]
        want_s |= wd[s]
    n = want_b & want_s
    require(terminal == {n} and all(not v & ~n for v in fixed), 'greatest')
    require((len(stable) == 1) == (c[n] == n == d[n]) ==
            dag(n, ((c, wc, left), (d, wd, right))), 'uniqueness')
    return stable, n, len(seen)


def market(name, buyers, sellers, quota):
    pairs = [(i, j) for i, row in enumerate(buyers, 1) for j in row]
    index = {e: 1 << k for k, e in enumerate(pairs)}
    require(set(index) == {(i, j) for j, row in enumerate(sellers, 1)
                           for i in row}, 'paired lists')

    def table(rows, side):
        lists = [[index[(i, j) if side == 0 else (j, i)] for j in row]
                 for i, row in enumerate(rows, 1)]
        return [sum(x for row in lists for x in [z for z in row if z & u][:quota])
                for u in range(1 << len(pairs))]

    c, d = table(buyers, 0), table(sellers, 1)
    s, n, count = audit(c, d, *({x: e[k] for e, x in index.items()} for k in (0, 1)))
    print(name, 'stable:', len(s), 'menus:', count, 'survivors:', n.bit_count())
    return index, c, d, s, n


def main():
    for mask in range(256):
        require(list(sub(mask)) == [u for u in range(mask, -1, -1) if u & mask == u],
                "complete subset enumeration")
    tables = list(rules())
    ids = {1: 0, 2: 0, 4: 0}
    require(len(tables) > 1, 'nonvacuous tables')
    count = sum(audit(c, d, ids, ids)[2] for c, d in product(tables, repeat=2))
    print('three contracts:', len(tables), 'rules;', len(tables)**2,
          'ordered markets;', count, 'reachable menu instances')
    i, c, d, s, n = market('full square', [[1, 2], [2, 1]], [[2, 1], [1, 2]], 2)
    require(s == {n} and n == 15, 'quota two')
    i, c, d, s, n = market('split witnesses', [[1, 3, 2], [2, 3], [3, 2, 1]],
                           [[3, 1], [1, 3, 2], [2, 1, 3]], 1)
    x = i[1, 3]
    a, b = (sum(i[j, k] for j, k in enumerate(row, 1))
            for row in ((1, 2, 3), (2, 3, 1)))
    require({a, b} <= s and x & c[b | x] & d[a | x] & n and
            not any(x & z for z in s), 'distinct witnesses')
    i, c, d, s, n = market('unit square', [[1, 2], [1, 2]], [[1, 2], [1, 2]], 1)
    require(s == {n} and n == i[1, 1] + i[2, 2], 'unique diagonal')
    i, c, d, s, n = market('unproposed', [[2, 1], [1]], [[2, 1], [1]], 1)
    require(s == {n} and c[7] == d[7] == c[d[7]] == d[c[7]] == n == 7 - i[1, 1],
            'two mirrored updates')
    c, d = [0, 1, 2, 3], [0, 1, 2, 2]
    wc, wd = willingness(c, 3), willingness(d, 3)
    require(wc[d[1]] & wd[c[1]] == 3 and wc[d[3]] & wd[c[3]] == 2,
            'not globally monotone')
    # x,y,z encoded as 1,2,4. The seller ranks yz above x above nothing.
    c = [2 if u & 2 else u & 1 for u in range(8)]
    d = [6 if u & 6 == 6 else u & 1 for u in range(8)]
    require(1 in outcomes(7, c, d) and not willingness(c, 7)[d[7]] & 1,
            'failure without substitutes')
    print('complements: stable x deleted; all regression checks passed')


if __name__ == '__main__':
    main()
