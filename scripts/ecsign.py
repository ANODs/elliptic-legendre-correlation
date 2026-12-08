"""
Shared helpers for the spectrum scripts (pure Python, no dependencies).

E : y^2 = f(x) = x^3 + a2 x^2 + a4 x + a6 over F_p, p an odd prime.
The sign of a point is eps(P) = chi(y(P)), eps(O) = 0, chi the Legendre symbol.

Provides: the group law, the group structure E(F_p) = Z/n1 x Z/n2 with a basis, the sign
sequence / sign array in that basis, and an FFT that works for every length (Bluestein).
"""
import cmath
import math


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


class Curve:
    def __init__(self, p, a2, a4, a6):
        self.p, self.a2, self.a4, self.a6 = p, a2 % p, a4 % p, a6 % p
        self._sq = None

    def f(self, x):
        return (((x + self.a2) * x + self.a4) * x + self.a6) % self.p

    def fder(self, x):
        return (3 * x * x + 2 * self.a2 * x + self.a4) % self.p

    def singular(self):
        # f and f' have a common root
        return any(self.f(x) == 0 and self.fder(x) == 0 for x in range(self.p))

    def roots(self):
        return [x for x in range(self.p) if self.f(x) == 0]

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            l = self.fder(x1) * pow(2 * y1, -1, p) % p
        else:
            l = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (l * l - self.a2 - x1 - x2) % p
        return (x3, (l * (x1 - x3) - y1) % p)

    def neg(self, P):
        return None if P is None else (P[0], -P[1] % self.p)

    def mul(self, k, P):
        if k < 0:
            return self.mul(-k, self.neg(P))
        R = None
        while k:
            if k & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            k >>= 1
        return R

    def points(self):
        """All points, O first (as None)."""
        p = self.p
        sq = {}
        for y in range(p):
            sq.setdefault(y * y % p, []).append(y)
        pts = [None]
        for x in range(p):
            for y in sq.get(self.f(x), ()):
                pts.append((x, y))
        return pts

    def eps(self, P):
        return 0 if P is None else chi(P[1], self.p)

    def a_inf(self, t):
        """Frobenius trace of w^2 = (x - t) f(x)."""
        p = self.p
        return -1 - sum(chi((x - t) * self.f(x), p) for x in range(p))

    def order(self, P, N, fac):
        o = N
        for l, e in fac:
            for _ in range(e):
                if self.mul(o // l, P) is None:
                    o //= l
                else:
                    break
        return o


def group_basis(E, pts, rng, tries=400):
    """Return (n1, n2, G1, G2) with E(F_p) = <G1> x <G2>, n1 | n2 (G1 is None when n1 = 1)."""
    N = len(pts)
    fac = factor(N)
    sample = [rng.choice(pts[1:]) for _ in range(min(tries, 4 * N))]
    orders = [E.order(P, N, fac) for P in sample]
    n2 = 1
    for o in orders:
        n2 = n2 * o // math.gcd(n2, o)
    G2 = next((P for P, o in zip(sample, orders) if o == n2), None)
    while G2 is None:  # an element of maximal order always exists
        P = rng.choice(pts[1:])
        if E.order(P, N, fac) == n2:
            G2 = P
    n1 = N // n2
    if n1 == 1:
        return 1, n2, None, G2
    log2 = {}
    Q = None
    for k in range(n2):
        log2[Q] = k
        Q = E.add(Q, G2)
    primes1 = [l for l, _ in factor(n1)]
    while True:
        P = rng.choice(pts[1:])
        m = log2[E.mul(n1, P)]
        G1 = E.add(P, E.mul(-(m // n1), G2))
        if all(E.mul(n1 // l, G1) not in log2 for l in primes1):
            return n1, n2, G1, G2


def sign_array(E, n1, n2, G1, G2):
    """s[a][b] = eps(a G1 + b G2); also returns the coordinates of every point."""
    rows, coord = [], {}
    R = None
    for a in range(n1):
        row, Q = [], R
        for b in range(n2):
            row.append(E.eps(Q))
            coord[Q] = (a, b)
            Q = E.add(Q, G2)
        rows.append(row)
        if G1 is not None:
            R = E.add(R, G1)
    return rows, coord


# ---------- discrete Fourier transform of any length ----------
def _fft_pow2(a, w, step):
    n = len(a)
    if n == 1:
        return a
    even = _fft_pow2(a[0::2], w, step * 2)
    odd = _fft_pow2(a[1::2], w, step * 2)
    h = n // 2
    t = [w[k * step] * odd[k] for k in range(h)]
    return [even[k] + t[k] for k in range(h)] + [even[k] - t[k] for k in range(h)]


def _fft2(a, inverse=False):
    n = len(a)
    sgn = 1 if inverse else -1
    w = [cmath.exp(sgn * 2j * math.pi * k / n) for k in range(n // 2)] or [1]
    out = _fft_pow2(list(a), w, 1)
    return [x / n for x in out] if inverse else out


def dft(x):
    """X_k = sum_n x_n exp(-2 pi i n k / N), any N (Bluestein's algorithm for large N)."""
    N = len(x)
    if N <= 48:
        w = [cmath.exp(-2j * math.pi * k / N) for k in range(N)]
        return [sum(x[n] * w[n * k % N] for n in range(N)) for k in range(N)]
    if N & (N - 1) == 0:
        return _fft2(x)
    c = [cmath.exp(-1j * math.pi * ((n * n) % (2 * N)) / N) for n in range(N)]
    M = 1
    while M < 2 * N - 1:
        M *= 2
    a = [x[n] * c[n] for n in range(N)] + [0] * (M - N)
    b = [0] * M
    b[0] = 1
    for n in range(1, N):
        b[n] = b[M - n] = c[n].conjugate()
    fa, fb = _fft2(a), _fft2(b)
    conv = _fft2([fa[i] * fb[i] for i in range(M)], inverse=True)
    return [c[k] * conv[k] for k in range(N)]


def dft2(rows):
    """2D transform of an n1 x n2 array: out[j][k] = sum s[a][b] exp(-2 pi i (ja/n1 + kb/n2))."""
    r = [dft(row) for row in rows]
    n1, n2 = len(r), len(r[0])
    cols = [dft([r[a][k] for a in range(n1)]) for k in range(n2)]
    return [[cols[k][j] for k in range(n2)] for j in range(n1)]


def random_curve(p, rng, roots=None):
    """Random nonsingular curve with a prescribed number of roots of f (None = any)."""
    while True:
        E = Curve(p, 0, rng.randrange(p), rng.randrange(p))
        r = E.roots()
        if roots is not None and len(r) != roots:
            continue
        if any(E.fder(e) == 0 for e in r):
            continue
        if (4 * E.a4 ** 3 + 27 * E.a6 ** 2) % p == 0:
            continue
        return E
