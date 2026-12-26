"""Small independent controls using only the Python standard library.

Build projective points and orthogonality by field tables, with no calls to
Lean or a graph library. Run with Python 3.10 or later.
"""
from itertools import combinations, product
import json

# (prime, coefficients of the monic modulus below its leading term)
FIELDS = [(2, [0]), (3, [0]), (2, [1, 1]), (5, [0]), (7, [0]),
          (2, [1, 1, 0]), (3, [1, 0]), (11, [0]), (13, [0]), (17, [0]), (19, [0])]


def require(ok):
    if not ok:
        raise ValueError("Independent control failed")


def field(p, coeff):
    k = len(coeff)
    q = p ** k
    elems = range(q)
    reps = [[x // p**i % p for i in range(k)] for x in elems]

    def pack(a):
        return sum((c % p) * p**i for i, c in enumerate(a[:k]))

    def mul(a, b):
        c = [0] * (2*k-1)
        for i, j in product(range(k), repeat=2):
            c[i+j] += a[i] * b[j]
        for d in reversed(range(k, len(c))):
            for i, v in enumerate(coeff):
                c[d-k+i] -= c[d] * v
        return pack(c)

    add = [[pack([x+y for x, y in zip(a, b)]) for b in reps] for a in reps]
    mult = [[mul(a, b) for b in reps] for a in reps]
    for i in elems:
        require(sorted(add[i]) == list(elems))
        if i:
            require(sorted(mult[i]) == list(elems))
    for i, j, k in product(elems, repeat=3):
        require(mult[i][add[j][k]] == add[mult[i][j]][mult[i][k]])
        require(mult[i][mult[j][k]] == mult[mult[i][j]][k])
    return q, add, mult


def graph(p, coeff):
    q, plus, times = field(p, coeff)
    pts = ([(1, a, b) for a, b in product(range(q), repeat=2)]
           + [(0, 1, a) for a in range(q)] + [(0, 0, 1)])
    n = q*q + q + 1
    require(len(pts) == len(set(pts)) == n)
    rows, absolute = [0] * n, []
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            dot = 0
            for a, b in zip(x, y):
                dot = plus[dot][times[a][b]]
            if dot == 0:
                if i == j:
                    absolute.append(i)
                else:
                    rows[i] |= 1 << j
    require(len(absolute) == q+1)
    require(all(r.bit_count() == q+1-(i in absolute) for i, r in enumerate(rows)))
    require(all((rows[i] & rows[j]).bit_count() <= 1 for i, j in combinations(range(n), 2)))
    require(sum(r.bit_count() for r in rows) == q * (q+1)**2)
    return q, rows, absolute


def signed_checks(q, rows):
    """Check off-diagonal commutators and all row sums from adjacency alone."""
    n = len(rows)
    require(n == q*(q+1))
    miss = [0] * n
    s = [q+1-r.bit_count() for r in rows]
    for i, j in combinations(range(n), 2):
        require((rows[i] >> j) & 1 == (rows[j] >> i) & 1)
        r = (rows[i] & rows[j]).bit_count()
        require(r <= 1)
        if r == 0:
            miss[i] |= 1 << j
            miss[j] |= 1 << i
    for i in range(n):
        require(not rows[i] & (1 << i))
        a = sum(s[j] for j in range(n) if rows[i] & (1 << j))
        require(miss[i].bit_count() == q*s[i] + a - 1)
        if rows[i].bit_count() % 2 == 1:
            require(miss[i] & rows[i])
    for i, j in combinations(range(n), 2):
        adj = (rows[i] >> j) & 1
        ab = (rows[i] & miss[j]).bit_count() + adj*s[j]
        ba = (rows[j] & miss[i]).bit_count() + adj*s[i]
        require(ab - ba == s[j] - s[i])
    return sum(s)


def verify(p, coeff):
    q, rows, absolute = graph(p, coeff)
    n = q*(q+1)
    m = q*(q+1)**2 // 2 - q
    for x in absolute:
        # Compress the mask after deleting bit x and remove the deleted row.
        rem = [(a & ((1 << x)-1)) | ((a >> (x+1)) << x)
               for i, a in enumerate(rows) if i != x]
        require(len(rem) == n and sum(a.bit_count() for a in rem) == 2*m)
        require(all((rem[i] & rem[j]).bit_count() <= 1 for i, j in combinations(range(n), 2)))
        old = [i - (i > x) for i in range(n+1) if rows[x] & (1 << i)]
        require(len(old) == q)
        require(all(not rem[i] & rem[j] for i, j in combinations(old, 2)))
        if x == absolute[0]:
            require(signed_checks(q, rem) == 2*q)
    # Stars exercise the signed identities when the centre exceeds q+1.
    star = [(1 << n)-2] + [1] * (n-1)
    require(signed_checks(q, star) == n*(q+1) - 2*(n-1))
    return dict(q=q, order_after=n, edges_after=m, deletions=len(absolute))


if __name__ == "__main__":
    data = [verify(p, f) for p, f in FIELDS]
    print(json.dumps({"checked": data, "total_deletions": sum(d["deletions"] for d in data),
                      "result": "PASS"}, indent=2))
