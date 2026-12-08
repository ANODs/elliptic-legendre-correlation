"""
Ambiguity function (Weyl-Heisenberg overlaps) of the sign function eps(P) = chi(y(P)) on E(F_p)
(pure Python; `python3 scripts/ambiguity_check.py`, about two minutes; pass `big` for p ~ 5000, 8000).

For a point T and a character psi of the finite group E(F_p) put

    Amb(T, psi) = sum_U eps(U) eps(U + T) psi(U).

When E(F_p) is cyclic with generator G this is the discrete periodic ambiguity function of the
sequence s(n) = eps(nG):  Amb(a, b) = sum_n s(n) s(n + a) w^(bn),  w = exp(2 pi i / N).
In general (E(F_p) = Z/n1 x Z/n2) it is the same thing for the n1 x n2 array on a torus and the
two-dimensional Weyl-Heisenberg group.

Claim checked here (see README, "Ambiguity function"). For every T = (t, y_T) with y_T != 0

    Amb(T, psi) = chi(-1) * sum over characters phi with phi^2 = psi of conj(phi(T)) * W(t, phi),
    W(t, phi)   = sum_{P in E(F_p)} xi_t(P) phi(P),   xi_t(P) = chi(x(P) - t),  xi_t(O) = 1,

and W(t, phi) is a real number with |W(t, phi)| <= 2 sqrt(q) (Weil: an L-function of degree 2).
The number of square roots phi of psi is 0 or 1 + R, R = number of roots of f in F_p. Hence

    R = 0 (odd group order):  |Amb(T, psi)| <= 2 sqrt(q)  for all (T, psi) != (O, 1),
    R > 0:                    |Amb(T, psi)| <= 2 (1 + R) sqrt(q)  when T is not a 2-torsion point,
                              but |Amb(T_e, 1)| = N - 1 - R at the 2-torsion points T_e = (e, 0),
                              so the ambiguity function is not flat.

The script computes the whole ambiguity function directly (one FFT per shift), and checks
  * the bound  max |Amb| / sqrt(q) <= 2  for odd group order, cyclic or not;
  * the termwise identity  eps(U) eps(U+T) = chi(-1) xi_t(2U + T)  for every U and every shift T;
  * the exact formula above (and that W is real) for a sample of shifts on every curve;
  * the first moment: the mean of |Amb|^2 over T != O and all psi equals N - 2 exactly (R = 0);
  * the moments of |Amb|^2 / q (prediction for large q: Sato-Tate, 1, 2, 5).
Control rows: curves with 2-torsion, the Legendre sequence, random signs, and two classical
complex sequences with a flat ambiguity function (Alltop, Bjorck).

The column "max/SIC" is  max |<v, D v>| * sqrt(N + 1)  for the unit vector v = s / |s| and the
N^2 - 1 nontrivial Weyl-Heisenberg operators D.  A SIC fiducial has all of them equal to 1;
for every unit vector their root mean square is 1.
"""
import cmath
import math
import random
import sys

from ecsign import Curve, chi, factor, is_prime, group_basis, sign_array, random_curve

EPS = 1e-6


# ---------- discrete Fourier transform of any length, with cached tables ----------
class Chirp:
    """X_k = sum_n x_n exp(-2 pi i n k / N) by Bluestein's algorithm; tables are built once."""
    _cache = {}

    @classmethod
    def get(cls, N):
        if N not in cls._cache:
            cls._cache[N] = cls(N)
        return cls._cache[N]

    def __init__(self, N):
        self.N = N
        M = 1
        while M < 2 * N - 1:
            M *= 2
        self.tw = []
        m = M
        while m > 1:
            self.tw.append([cmath.exp(-2j * math.pi * k / m) for k in range(m // 2)])
            m //= 2
        self.c = [cmath.exp(-1j * math.pi * ((n * n) % (2 * N)) / N) for n in range(N)]
        b = [0j] * M
        b[0] = 1
        for n in range(1, N):
            b[n] = b[M - n] = self.c[n].conjugate()
        self.fb = self._fft(b, 0)
        self.pad = [0j] * (M - N)
        self.scale = [z / M for z in self.c]

    def _fft(self, a, lvl):
        n = len(a)
        if n == 1:
            return a
        if n == 2:
            return [a[0] + a[1], a[0] - a[1]]
        ev = self._fft(a[0::2], lvl + 1)
        od = self._fft(a[1::2], lvl + 1)
        t = [w * o for w, o in zip(self.tw[lvl], od)]
        return [e + x for e, x in zip(ev, t)] + [e - x for e, x in zip(ev, t)]

    def dft(self, x):
        if self.N == 1:
            return [complex(x[0])]
        fa = self._fft([u * v for u, v in zip(x, self.c)] + self.pad, 0)
        conv = self._fft([(u * v).conjugate() for u, v in zip(fa, self.fb)], 0)
        return [s * z.conjugate() for s, z in zip(self.scale, conv)]


def dft_grid(rows):
    """out[j][k] = sum_{i,l} rows[i][l] exp(-2 pi i (j i / n1 + k l / n2))."""
    n1, n2 = len(rows), len(rows[0])
    r = [Chirp.get(n2).dft(row) for row in rows]
    if n1 == 1:
        return r
    C1 = Chirp.get(n1)
    cols = [C1.dft([r[i][k] for i in range(n1)]) for k in range(n2)]
    return [[cols[k][j] for k in range(n2)] for j in range(n1)]


# ---------- the sign function on the group E(F_p) = Z/n1 x Z/n2 ----------
class SignGrid:
    def __init__(self, E, rng):
        self.E, self.p = E, E.p
        pts = E.points()
        self.N = len(pts)
        self.R = len(E.roots())
        self.n1, self.n2, G1, G2 = group_basis(E, pts, rng)
        self.rows, coord = sign_array(E, self.n1, self.n2, G1, G2)
        self.x = [[0] * self.n2 for _ in range(self.n1)]
        for P, (i, l) in coord.items():
            self.x[i][l] = None if P is None else P[0]
        self.chi_tab = [chi(a, self.p) for a in range(self.p)]
        self.sgn = chi(-1, self.p)

    def product(self, a1, a2):
        """U -> eps(U) eps(U + T) for T = (a1, a2)."""
        n1, rows = self.n1, self.rows
        out = []
        for i in range(n1):
            r2 = rows[(i + a1) % n1]
            out.append([u * v for u, v in zip(rows[i], r2[a2:] + r2[:a2])])
        return out

    def xi(self, a1, a2):
        """P -> xi_t(P) = chi(x(P) - t), xi_t(O) = 1, for t = x(T), T = (a1, a2)."""
        t, p, tab = self.x[a1][a2], self.p, self.chi_tab
        out = [[tab[(x - t) % p] if x is not None else 1 for x in row] for row in self.x]
        return out

    def termwise_ok(self, a1, a2, prod, xi):
        """eps(U) eps(U+T) == chi(-1) xi_t(2U + T) for every U."""
        n1, n2, sgn = self.n1, self.n2, self.sgn
        idx = [(2 * l + a2) % n2 for l in range(n2)]
        for i in range(n1):
            xr = xi[(2 * i + a1) % n1]
            if prod[i] != [sgn * xr[k] for k in idx]:
                return False
        return True

    def formula_error(self, a1, a2, F, xi):
        """max |Amb(T, psi) - chi(-1) sum_{phi^2 = psi} conj(phi(T)) W(t, phi)| and max |Im W|."""
        n1, n2 = self.n1, self.n2
        Xi = dft_grid(xi)          # Xi[c1][c2] = W(t, phi_c), phi_c(i, l) = exp(-2 pi i (c1 i/n1 + c2 l/n2))
        pred = [[0j] * n2 for _ in range(n1)]
        im = 0.0
        for c1 in range(n1):
            for c2 in range(n2):
                w = Xi[c1][c2]
                im = max(im, abs(w.imag))
                ph = cmath.exp(2j * math.pi * (c1 * a1 / n1 + c2 * a2 / n2))   # conj(phi_c(T))
                pred[2 * c1 % n1][2 * c2 % n2] += self.sgn * ph * w
        err = max(abs(F[j][k] - pred[j][k]) for j in range(n1) for k in range(n2))
        return err, im


def scan_curve(G, rng, samples=6):
    """The whole ambiguity function of the sign grid G. One of T, -T is enough: |Amb| is the same."""
    n1, n2, q, N = G.n1, G.n2, G.p, G.N
    shifts = []
    for a1 in range(n1):
        for a2 in range(n2):
            neg = (-a1 % n1, -a2 % n2)
            if (a1, a2) != (0, 0) and (a1, a2) <= neg:
                shifts.append((a1, a2, neg == (a1, a2)))
    generic = [s for s in shifts if not s[2]]
    sample = set(rng.sample(generic, min(samples, len(generic))))
    mx = mx_tors = err = im = 0.0
    mom = [0.0, 0.0, 0.0]
    termwise = True
    for a1, a2, tors in shifts:
        prod = G.product(a1, a2)
        F = dft_grid(prod)
        v = [(z.real * z.real + z.imag * z.imag) / q for row in F for z in row]
        if tors:
            mx_tors = max(mx_tors, max(v))
            continue
        mx = max(mx, max(v))
        mom[0] += sum(v)
        mom[1] += sum(u * u for u in v)
        mom[2] += sum(u * u * u for u in v)
        xi = G.xi(a1, a2)
        termwise &= G.termwise_ok(a1, a2, prod, xi)
        if (a1, a2, tors) in sample:
            e, i = G.formula_error(a1, a2, F, xi)
            err, im = max(err, e), max(im, i)
    cnt = len(generic) * N
    # the line T = O: Amb(O, psi) = sum_{y(U) != 0} psi(U)
    F0 = dft_grid(G.product(0, 0))
    line0 = max(abs(F0[j][k]) for j in range(n1) for k in range(n2) if (j, k) != (0, 0))
    return dict(max=math.sqrt(mx), max_tors=math.sqrt(mx_tors), mom=[m / cnt for m in mom],
                termwise=termwise, err=err, im=im, line0=line0)


def scan_sequence(s):
    """max |sum_n s(n+a) conj(s(n)) w^(bn)| for a sequence s: over 0 < a < N, a != N/2 (min too),
    at a = N/2, and on the line a = 0, b != 0."""
    N = len(s)
    C = Chirp.get(N)
    sc = [complex(z).conjugate() for z in s]
    mx = mx_half = 0.0
    mn = float("inf")
    for a in range(1, N // 2 + 1):
        F = C.dft([u * v for u, v in zip(s[a:] + s[:a], sc)])
        v = [abs(z) for z in F]
        if 2 * a == N:
            mx_half = max(v)
        else:
            mx, mn = max(mx, max(v)), min(mn, min(v))
    F0 = C.dft([u * v for u, v in zip(s, sc)])
    return dict(max=mx, min=mn, max_half=mx_half, line0=max(abs(z) for z in F0[1:]))


def find_curve(p, rng, roots, want):
    """Random curve over F_p with the given number of roots of f and want(SignGrid) true."""
    while True:
        G = SignGrid(random_curve(p, rng, roots=roots), rng)
        if want(G):
            return G


def describe(G):
    fac = "*".join(f"{l}^{e}" if e > 1 else f"{l}" for l, e in factor(G.N))
    kind = "prime" if is_prime(G.N) else fac
    group = f"Z/{G.N}" if G.n1 == 1 else f"Z/{G.n1} x Z/{G.n2}"
    return f"p = {G.p:5d}, N = {G.N:5d} ({kind}), {group}"


def odd_row(G, rng):
    """Row for a curve of odd order: the bound 2 sqrt(q) and the exact statements."""
    q, N = G.p, G.N
    d = scan_curve(G, rng)
    sic = d["max"] * math.sqrt(q) * math.sqrt(N + 1) / (N - 1)
    m1 = (N - 2) / q
    good = (d["max"] <= 2 + EPS and d["termwise"] and d["err"] < EPS and d["im"] < EPS
            and abs(d["mom"][0] - m1) < EPS and abs(d["line0"] - 1) < EPS)
    print(f"{describe(G)}: max |Amb|/sqrt(q) = {d['max']:.5f} (claim <= 2), max/SIC = {sic:.3f}, "
          f"moments of |Amb|^2/q {[round(m, 3) for m in d['mom']]} (first = (N-2)/q = {m1:.3f}), "
          f"termwise identity {'holds' if d['termwise'] else 'FAILS'}, "
          f"formula error {d['err']:.1e}, |Im W| {d['im']:.1e}  {'OK' if good else 'FAIL'}")
    return good, d


def part_cyclic(rng, big):
    print("Part 1: cyclic E(F_p) of odd order N, sequence s(n) = eps(nG)")
    ok = True
    primes = [101, 211, 307, 401, 499, 701, 997, 1499, 2003]
    plan = [(p, kind) for p in primes for kind in ("prime", "composite")] + [(3001, "composite")]
    if big:
        plan += [(4999, "prime"), (8009, "composite")]
    for p, kind in plan:
        want_prime = kind == "prime"
        G = find_curve(p, rng, 0, lambda g: g.n1 == 1 and is_prime(g.N) == want_prime)
        good, _ = odd_row(G, rng)
        ok &= good
    # many small curves
    small = [p for p in range(30, 300) if is_prime(p)]
    worst, count, moms = 0.0, 80, [0.0, 0.0, 0.0]
    all_good = True
    for _ in range(count):
        G = find_curve(rng.choice(small), rng, 0, lambda g: g.n1 == 1)
        d = scan_curve(G, rng, samples=2)
        worst = max(worst, d["max"])
        all_good &= (d["max"] <= 2 + EPS and d["termwise"] and d["err"] < EPS and d["im"] < EPS
                     and abs(d["mom"][0] - (G.N - 2) / G.p) < EPS)
        for i in range(3):
            moms[i] += d["mom"][i] / count
    ok &= all_good
    print(f"p in [{small[0]}, {small[-1]}], {count} random cyclic curves of odd order: "
          f"max |Amb|/sqrt(q) = {worst:.4f} (claim <= 2), mean moments {[round(m, 3) for m in moms]} "
          f"(Sato-Tate: [1, 2, 5]), exact statements hold  {'OK' if all_good else 'FAIL'}")
    return ok


def part_noncyclic(rng):
    print("Part 2: non-cyclic E(F_p) = Z/n1 x Z/n2 of odd order, two-dimensional Weyl-Heisenberg group")
    ok = True
    # square arrays n x n from y^2 = x^3 + b over p = n^2 +- n + 1
    for n in (9, 15, 21):
        done = False
        for p in (n * n + n + 1, n * n - n + 1):
            if done or not is_prime(p):
                continue
            for b in range(1, p):
                E = Curve(p, 0, 0, b)
                if E.roots() or len(E.points()) != n * n:
                    continue
                G = SignGrid(E, rng)
                if G.n1 != n:
                    continue
                good, _ = odd_row(G, rng)
                ok &= good
                done = True
                break
    for p in (163, 307, 631, 991):
        G = find_curve(p, rng, 0, lambda g: g.n1 > 1)
        good, _ = odd_row(G, rng)
        ok &= good
    return ok


def part_controls(rng):
    print("Part 3: controls")
    ok = True
    # curves with 2-torsion
    for p, R in ((307, 1), (997, 1), (211, 3), (499, 3)):
        G = find_curve(p, rng, R, lambda g: True)
        q, N = G.p, G.N
        d = scan_curve(G, rng)
        peak = (N - 1 - R) / math.sqrt(q)
        good = (d["max_tors"] > 2 and abs(d["max_tors"] - peak) < EPS and d["max"] <= 2 * (1 + R) + EPS
                and d["termwise"] and d["err"] < EPS and d["im"] < EPS)
        ok &= good
        print(f"2-torsion, R = {R}, {describe(G)}: at 2-torsion shifts max |Amb|/sqrt(q) = "
              f"{d['max_tors']:.2f} = (N-1-R)/sqrt(q) (bound 2 fails, as expected); "
              f"at all other shifts {d['max']:.4f} (claim <= {2 * (1 + R)}), "
              f"formula error {d['err']:.1e}  {'OK' if good else 'FAIL'}")
    # Legendre sequence
    for p in (307, 1009, 2003):
        d = scan_sequence([chi(n, p) for n in range(p)])
        r = d["max"] / math.sqrt(p)
        good = r <= 2 + EPS
        ok &= good
        print(f"Legendre sequence chi(n), N = p = {p}: max |Amb|/sqrt(N) = {r:.4f} (Weil: <= 2), "
              f"max/SIC = {d['max'] * math.sqrt(p + 1) / (p - 1):.3f}  {'OK' if good else 'FAIL'}")
    # random signs
    for N, count in ((307, 8), (1009, 4)):
        ms = sorted(scan_sequence([rng.choice((-1, 1)) for _ in range(N)])["max"] / math.sqrt(N)
                    for _ in range(count))
        good = ms[0] > 2
        ok &= good
        print(f"random signs, N = {N}, {count} samples: max |Amb|/sqrt(N) from {ms[0]:.3f} to {ms[-1]:.3f} "
              f"(no bound; typical size sqrt(ln(N^2/2)) = {math.sqrt(math.log(N * N / 2)):.2f}, "
              f"grows with N)  {'OK' if good else 'FAIL'}")
    # Alltop cubic-phase sequence: |Amb| = sqrt(p) for every a != 0
    for p in (307, 1009):
        d = scan_sequence([cmath.exp(2j * math.pi * (n ** 3 % p) / p) for n in range(p)])
        lo, hi = d["min"] / math.sqrt(p), d["max"] / math.sqrt(p)
        good = abs(lo - 1) < EPS and abs(hi - 1) < EPS and d["line0"] < EPS
        ok &= good
        print(f"Alltop exp(2 pi i n^3 / p), N = p = {p}: |Amb|/sqrt(N) in [{lo:.4f}, {hi:.4f}] for a != 0 "
              f"(exactly 1), 0 on the line a = 0, max/SIC = {hi * math.sqrt(p + 1) / math.sqrt(p):.3f}  "
              f"{'OK' if good else 'FAIL'}")
    # Bjorck sequences (constant amplitude, zero autocorrelation)
    for p in (307, 1009):
        if p % 4 == 1:
            th = math.acos(1 / (1 + math.sqrt(p)))
            s = [cmath.exp(1j * th * chi(n, p)) for n in range(p)]
        else:
            th = math.acos((1 - p) / (1 + p))
            s = [cmath.exp(1j * th) if chi(n, p) == -1 else 1 + 0j for n in range(p)]
        d = scan_sequence(s)
        auto =max(abs(sum(s[(n + a) % p] * s[n].conjugate() for n in range(p))) for a in (1, 2, 3))
        r = d["max"] / math.sqrt(p)
        bound = 2 + 4 / math.sqrt(p)
        good = r <= bound + EPS and auto < EPS and d["line0"] < EPS
        ok &= good
        print(f"Bjorck sequence, N = p = {p} (p = {p % 4} mod 4): max |Amb|/sqrt(N) = {r:.4f} "
              f"(<= 2 + 4/sqrt(p) = {bound:.3f}), autocorrelation {auto:.1e}, "
              f"max/SIC = {d['max'] * math.sqrt(p + 1) / p:.3f}  {'OK' if good else 'FAIL'}")
    return ok


def part_lengths(limit=10 ** 6):
    """Which lengths occur: an odd N is the order of a cyclic E(F_p) as soon as N lies strictly inside
    the Hasse interval of a prime p >= 5 (Deuring: every order in the interval occurs; Rueck: for an
    ordinary trace the cyclic group structure occurs, and an odd order over F_p is ordinary).
    This part only checks the arithmetic condition |N - p - 1| < 2 sqrt(p)."""
    print("Part 4: lengths")
    top = limit + 4 * int(math.sqrt(limit)) + 10
    sieve = bytearray([1]) * (top + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(top ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    primes = [i for i in range(5, top + 1) if sieve[i]]
    missing, fewest, lo, hi = 0, None, 0, 0
    for N in range(3, limit, 2):
        r = math.sqrt(N)
        while primes[lo] <= (r - 1) ** 2 - 1:
            lo += 1
        hi = max(hi, lo)
        while primes[hi] < (r + 1) ** 2 + 1:
            hi += 1
        cnt = sum(1 for p in primes[lo:hi] if (N - p - 1) ** 2 < 4 * p)
        missing += cnt == 0
        fewest = cnt if fewest is None else min(fewest, cnt)
    good = missing == 0
    print(f"odd N in [3, {limit}): {missing} lengths lie in no Hasse interval of a prime p >= 5 "
          f"(every N has at least {fewest} such primes)  {'OK' if good else 'FAIL'}")
    return good


def main():
    big = len(sys.argv) > 1 and sys.argv[1] == "big"
    rng = random.Random(2026)
    ok = part_cyclic(rng, big)
    ok &= part_noncyclic(rng)
    ok &= part_controls(rng)
    ok &= part_lengths()
    print("ALL OK" if ok else "SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
