"""
Level n: characters of order n of the n-division polynomial
(pure Python; `python3 scripts/leveln_check.py`, a few seconds).

E : y^2 = f(x) = x^3 + a2 x^2 + a4 x + a6 over F_p with p = 1 mod n, chi a character of order n,
psi_n the n-division polynomial (divisor [n]^*(O) - n^2 (O)). The level-n sign and its autocorrelation:

    s(P) = chi(psi_n(P)),   s = 0 at O and on E[n],        A_n(T) = sum_U s(U) * conj(s(U + T)).

Levels 2 and 3 are eps(P) = chi(y) and chi_3(psi_3(x)) from the other scripts. For T != O let G_T be
the function on E with divisor

    ((n-1)T) + (n-1) (-T) - n (O),

normalised to have leading coefficient 1 at O (a product of lines y - lambda x - nu divided by
vertical lines x - c). For n = 2 it is x - t, for n = 3 the tangent line at -T. The value of
chi(G_T) at O is 1 when (n-1)T != O (the pole has order n) and 0 when (n-1)T = O.

Part 1, curves WITHOUT rational n-torsion, T with (n-1)T != O:
  (1) pointwise:  s(U) conj(s(U+T)) = chi(-psi_{n-1}(T)) * chi(G_T(nU + (n-1)T));
      this is the identity psi_n(U) / psi_n(U+T) = -psi_{n-1}(T) G_T(nU + (n-1)T) h(U)^n,
      proved in the README with Weierstrass sigma functions;
  (2) A_n(T) = chi(-psi_{n-1}(T)) * sum_{V in E(F_p)} chi(G_T(V));
  (3) A_n(T) is real and every Galois conjugate has absolute value <= 2 sqrt(p);
  (4) A_n(T) lies in Z[zeta_n + 1/zeta_n]: a rational integer for n = 2, 3, 4, 6, usually not for
      n = 5, 7, 8. The script reports how often it is a rational integer.
  A control replaces the shift (n-1)T by (n-2)T in (1); it must fail.

Part 2, the same sums over F_{p^2} for small p: with S1 = sum over E(F_p) of chi(G_T) and S2 = sum over
E(F_{p^2}) of chi(Norm(G_T)), the sum is -(alpha + beta) for a rank-2 piece exactly when
S2 = -(alpha^2 + beta^2). Checked in the form  (S1^2 + S2) / 2 = p * conj(chi(-psi_{n-1}(T)))^2,
which also says that alpha * beta * chi(-psi_{n-1}(T))^2 = p.

Part 3, curves WITH rational n-torsion: (1) still holds, and for T outside E[n] the script reports
max |A_n(T)| / sqrt(p) against 2 * #E[n](F_p).

Part 4, an explicit model for odd n (it is the cubic E'_T of level 3 when n = 3). Let
c = -psi_{n-1}(T), B = -(n-2)T, and sigma(V) = (n-2)T - V, so that V, sigma(V), B lie on a line;
let u be its slope and u1 the slope of the line through B and -T. Then
    G_T(V) G_T(sigma V) = kappa (u - u1)^n,   kappa = psi_{n-1}(T)^(n-2) / psi_{n-2}(T)^n,
    tau(u) = G_T(V) + G_T(sigma V)            is a polynomial in u,
so kappa c^2 = lambda^n with lambda = psi_{n-1}(T) / psi_{n-2}(T), and with the Dickson polynomial
D_n(w + m/w, m) = w^n + (m/w)^n the curve
    D_n(v, lambda (u - u1)) = c tau(u)
has p + sum_{j=1}^{(n-1)/2} A_n^{(j)}(T) + O(1) affine points, where A_n^{(j)} is the autocorrelation
for chi^j. The script checks the norm identity with this kappa exactly (for n = 3..8) and, for odd
n, that the difference stays within (n-1)(n-3)/2 + n (points at infinity and singular points; a
heuristic bound, not a proof).
"""
import cmath
import math
import random
import sys

from ecsign import Curve, is_prime


def char_index(p, n):
    """a -> k with chi(a) = zeta_n^k (None at 0), for a fixed character chi of order n."""
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if all(pow(z, n // l, p) != 1 for l in range(2, n + 1) if n % l == 0 and is_prime(l)):
            break
    idx, w = {}, 1
    for k in range(n):
        idx[w] = k
        w = w * z % p
    return lambda a: None if a % p == 0 else idx[pow(a % p, (p - 1) // n, p)]


def psi(E, n, P):
    """psi_n(P) by the standard recurrence (b-invariants of y^2 = x^3 + a2 x^2 + a4 x + a6)."""
    p = E.p
    x, y = P
    b2, b4, b6 = 4 * E.a2, 2 * E.a4, 4 * E.a6
    b8 = 4 * E.a2 * E.a6 - E.a4 ** 2
    ps = [0, 1, 2 * y % p,
          (3 * x ** 4 + b2 * x ** 3 + 3 * b4 * x * x + 3 * b6 * x + b8) % p,
          2 * y * (2 * x ** 6 + b2 * x ** 5 + 5 * b4 * x ** 4 + 10 * b6 * x ** 3 + 10 * b8 * x * x
                   + (b2 * b8 - b4 * b6) * x + b4 * b8 - b6 * b6) % p]
    for k in range(5, n + 1):
        m = k // 2
        if k % 2:
            v = ps[m + 2] * ps[m] ** 3 - ps[m - 1] * ps[m + 1] ** 3
        elif y == 0:
            v = 0
        else:
            v = ps[m] * (ps[m + 2] * ps[m - 1] ** 2 - ps[m - 2] * ps[m + 1] ** 2) * pow(2 * y, -1, p)
        ps.append(v % p)
    return ps[n]


# Polynomials mod p are coefficient lists; a function a(x) + b(x) y on E is the pair (a, b).

def padd(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] = (r[i + j] + u * v) % p
    return r


def pdiv_lin(a, c, p):
    """a / (x - c); the division must be exact."""
    if not a:
        return []
    q, r = [0] * (len(a) - 1), 0
    for i in range(len(a) - 1, 0, -1):
        r = (a[i] + r * c) % p
        q[i - 1] = r
    assert (a[0] + r * c) % p == 0
    return q


def peval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def fmul(E, F, G):
    p = E.p
    fx = [E.a6, E.a4, E.a2, 1]
    return (padd(pmul(F[0], G[0], p), pmul(pmul(F[1], G[1], p), fx, p), p),
            padd(pmul(F[0], G[1], p), pmul(F[1], G[0], p), p))


def vert(E, C):
    return ([1], []) if C is None else ([-C[0] % E.p, 1], [])


def line(E, A, B):
    """The line through A and B (tangent if A = B), with coefficient 1 at y, or a vertical line."""
    p = E.p
    if A is None:
        return vert(E, B)
    if B is None:
        return vert(E, A)
    if A[0] == B[0] and (A[1] + B[1]) % p == 0:
        return vert(E, A)
    if A == B:
        l = E.fder(A[0]) * pow(2 * A[1], -1, p) % p
    else:
        l = (B[1] - A[1]) * pow(B[0] - A[0], -1, p) % p
    return ([(-A[1] + l * A[0]) % p, -l % p], [1])


def osc(E, n, T):
    """G_T: divisor ((n-1)T) + (n-1)(-T) - n(O), leading coefficient 1 at O.

    With P = -T it is the product of the lines through mP and P for m = 1..n-2 divided by the
    vertical lines through mP for m = 2..n-2 (Miller's function f_{n-2,P} times the last line)."""
    P = E.neg(T)
    if n == 2:
        return vert(E, P)
    F, R, den = ([1], []), P, []
    for m in range(1, n - 1):
        if m >= 2 and R is not None:
            den.append(R[0])
        F = fmul(E, F, line(E, R, P))
        R = E.add(R, P)
    for c in den:
        F = (pdiv_lin(F[0], c, E.p), pdiv_lin(F[1], c, E.p))
    return F


def feval(E, F, V):
    return (peval(F[0], V[0], E.p) + peval(F[1], V[0], E.p) * V[1]) % E.p


def pick_curve(p, n, rng, torsion):
    """A random curve whose group order is prime to n (torsion=False) or which has n-torsion."""
    while True:
        E = Curve(p, rng.randrange(p), rng.randrange(p), rng.randrange(p))
        if E.singular():
            continue
        pts = E.points()
        tors = [P for P in pts[1:] if E.mul(n, P) is None]
        if torsion == (math.gcd(len(pts), n) > 1):
            # psi_n vanishes exactly on the points of order dividing n
            assert all((psi(E, n, P) == 0) == (P in tors) for P in pts[1:])
            return E, pts, tors


def correlate(E, n, e, pts, s, T, G, shift_mult):
    """Counts of the exponents of s(U) conj(s(U+T)); the set of exponents of the constant in (1)."""
    cnt, consts = [0] * n, set()
    shift = E.mul(shift_mult, T)
    for U in pts[1:]:
        W = E.add(U, T)
        if W is None or s[U] is None or s[W] is None:
            continue
        k = (s[U] - s[W]) % n
        cnt[k] += 1
        V = E.add(E.mul(n, U), shift)
        g = 0 if V is None else e(feval(E, G, V))      # chi(G_T) = 1 at O
        if g is not None:
            consts.add((k - g) % n)
    return cnt, consts


def complete_sum(E, n, e, pts, G):
    c = [0] * n
    c[0] += 1                                          # the point O
    for V in pts[1:]:
        g = e(feval(E, G, V))
        if g is not None:
            c[g] += 1
    return c


def part1(rng, levels):
    print("Part 1: curves without rational n-torsion")
    ok = True
    for n in levels:
        zeta = cmath.exp(2j * math.pi / n)
        units = [j for j in range(1, n) if math.gcd(j, n) == 1]
        primes = [p for p in range(40, 400) if is_prime(p) and p % n == 1]
        good, total, control, rational, worst = [0, 0, 0], 0, 0, 0, 0.0
        for _ in range(10):
            p = rng.choice(primes)
            e = char_index(p, n)
            E, pts, _ = pick_curve(p, n, rng, torsion=False)
            s = {P: e(psi(E, n, P)) for P in pts[1:]}
            shifts = [T for T in pts[1:] if E.mul(n - 1, T) is not None]
            for T in rng.sample(shifts, 10):
                G = osc(E, n, T)
                c = e(-psi(E, n - 1, T))
                cnt, consts = correlate(E, n, e, pts, s, T, G, n - 1)
                _, wrong = correlate(E, n, e, pts, s, T, G, n - 2)
                A = [sum(m * zeta ** (j * k) for k, m in enumerate(cnt)) for j in units]
                S = sum(m * zeta ** k for k, m in enumerate(complete_sum(E, n, e, pts, G)))
                good[0] += consts == {c}
                good[1] += abs(zeta ** c * S - A[0]) < 1e-7
                good[2] += all(abs(a.imag) < 1e-7 and abs(a) <= 2 * math.sqrt(p) + 1e-7 for a in A)
                control += len(wrong) == 1
                rational += abs(A[0].real - round(A[0].real)) < 1e-7
                worst = max(worst, max(abs(a) for a in A) / math.sqrt(p))
                total += 1
        fine = good == [total] * 3 and control < total // 4
        ok &= fine and (rational == total or n not in (2, 3, 4, 6))
        print(f"  n = {n}: pointwise {good[0]}/{total}, sum over G_T {good[1]}/{total}, "
              f"real and <= 2 sqrt(p) in all conjugates {good[2]}/{total} (max {worst:.3f} sqrt(p)), "
              f"rational integer {rational}/{total}, control passes {control}/{total}  "
              f"{'OK' if fine else 'FAIL'}")
    return ok


class Fp2:
    """F_p[w] / (w^2 - d), elements as pairs; a table of square roots."""

    def __init__(self, p):
        self.p = p
        self.d = next(d for d in range(2, p) if pow(d, (p - 1) // 2, p) == p - 1)
        self.sqrt = {}
        for a in range(p):
            for b in range(p):
                self.sqrt.setdefault(self.mul((a, b), (a, b)), (a, b))

    def mul(self, u, v):
        p = self.p
        return ((u[0] * v[0] + self.d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def horner(self, coeffs, x):
        r = (0, 0)
        for c in reversed(coeffs):
            r = self.mul(r, x)
            r = ((r[0] + c) % self.p, r[1])
        return r

    def norm(self, u):
        return (u[0] * u[0] - self.d * u[1] * u[1]) % self.p


def part2(rng, levels, per_level=6):
    print("Part 2: the same sums over F_{p^2} (rank 2)")
    ok, fields = True, {}
    for n in levels:
        zeta = cmath.exp(2j * math.pi / n)
        primes = [p for p in range(11, 80) if is_prime(p) and p % n == 1]
        good, total = 0, 0
        while total < per_level:
            p = rng.choice(primes)
            e = char_index(p, n)
            E, pts, _ = pick_curve(p, n, rng, torsion=False)
            T = rng.choice([T for T in pts[1:] if E.mul(n - 1, T) is not None])
            G = osc(E, n, T)
            c = e(-psi(E, n - 1, T))
            S1 = sum(m * zeta ** k for k, m in enumerate(complete_sum(E, n, e, pts, G)))
            K = fields.setdefault(p, Fp2(p))
            cnt = [0] * n
            cnt[0] += 1                                # the point O
            fx = [E.a6, E.a4, E.a2, 1]
            for a in range(p):
                for b in range(p):
                    x = (a, b)
                    y = K.sqrt.get(K.horner(fx, x))
                    if y is None:
                        continue
                    ga, gb = K.horner(G[0], x), K.mul(K.horner(G[1], x), y)
                    signs = (1,) if y == (0, 0) else (1, -1)
                    for sg in signs:
                        g = e(K.norm(((ga[0] + sg * gb[0]) % p, (ga[1] + sg * gb[1]) % p)))
                        if g is not None:
                            cnt[g] += 1
            S2 = sum(m * zeta ** k for k, m in enumerate(cnt))
            good += abs((S1 * S1 + S2) / 2 - p * zeta ** (-2 * c)) < 1e-6
            total += 1
        fine = good == total
        ok &= fine
        print(f"  n = {n}: (S1^2 + S2)/2 = p conj(chi(-psi_(n-1)(T)))^2 on {good}/{total} shifts  "
              f"{'OK' if fine else 'FAIL'}")
    return ok


def part3(rng, levels):
    print("Part 3: curves with rational n-torsion")
    ok = True
    for n in levels:
        zeta = cmath.exp(2j * math.pi / n)
        units = [j for j in range(1, n) if math.gcd(j, n) == 1]
        primes = [p for p in range(40, 400) if is_prime(p) and p % n == 1]
        good, total, worst = 0, 0, {}
        for _ in range(10):
            p = rng.choice(primes)
            e = char_index(p, n)
            E, pts, tors = pick_curve(p, n, rng, torsion=True)
            s = {P: e(psi(E, n, P)) for P in pts[1:]}
            shifts = [T for T in pts[1:] if T not in tors and E.mul(n - 1, T) is not None]
            for T in rng.sample(shifts, 10):
                G = osc(E, n, T)
                cnt, consts = correlate(E, n, e, pts, s, T, G, n - 1)
                A = [sum(m * zeta ** (j * k) for k, m in enumerate(cnt)) for j in units]
                good += consts <= {e(-psi(E, n - 1, T))}      # empty if every G_T value is 0
                total += 1
                k = 1 + len(tors)
                worst[k] = max(worst.get(k, 0.0), max(abs(a) for a in A) / math.sqrt(p))
        fine = good == total and all(v <= 2 * k + 1e-7 for k, v in worst.items())
        ok &= fine
        report = ", ".join(f"#E[n] = {k}: max {v:.2f} (bound {2 * k})" for k, v in sorted(worst.items()))
        print(f"  n = {n}: pointwise {good}/{total}; |A_n|/sqrt(p): {report}  {'OK' if fine else 'FAIL'}")
    return ok


def model_data(E, n, T, G):
    """u1 and, for each slope u, the trace and norm of G_T at the two further points of the line
    of slope u through B = -(n-2)T. None in the degenerate cases."""
    p = E.p
    B, mT = E.neg(E.mul(n - 2, T)), E.neg(T)
    if B is None:
        return None
    if B == mT:
        if B[1] == 0:
            return None
        u1 = E.fder(B[0]) * pow(2 * B[1], -1, p) % p
    elif B[0] == mT[0]:
        return None
    else:
        u1 = (mT[1] - B[1]) * pow(mT[0] - B[0], -1, p) % p
    out = []
    for u in range(p):
        nu = (B[1] - u * B[0]) % p
        sm = (u * u - E.a2 - B[0]) % p                 # x(V) + x(sigma V)
        pr = (E.a4 - 2 * u * nu - B[0] * sm) % p       # x(V) x(sigma V)
        P = padd(G[0], pmul(G[1], [nu, u], p), p)      # G_T on the line, a polynomial in x
        al, be = 0, 0                                  # P mod x^2 - sm x + pr = al x + be
        for coef in reversed(P):
            al, be = (al * sm + be) % p, (-al * pr + coef) % p
        out.append(((al * sm + 2 * be) % p, (al * al * pr + al * be * sm + be * be) % p))
    return u1, out


def dickson_count(p, n, lam, u1, c, tn):
    """Affine points of D_n(v, lam (u - u1)) = c tau(u)."""
    N = 0
    for u in range(p):
        m, tau = lam * (u - u1) % p, c * tn[u][0] % p
        for v in range(p):
            d0, d1 = 2, v
            for _ in range(n - 1):
                d0, d1 = d1, (v * d1 - m * d0) % p
            N += d1 == tau
    return N


def part4(rng, levels):
    print("Part 4: the norm identity and the Dickson model")
    ok = True
    for n in levels:
        zeta = cmath.exp(2j * math.pi / n)
        primes = [p for p in range(40, 200) if is_prime(p) and p % n == 1]
        ident, total, diffs = 0, 0, []
        while total < 30:
            p = rng.choice(primes)
            e = char_index(p, n)
            E, pts, _ = pick_curve(p, n, rng, torsion=False)
            s = {P: e(psi(E, n, P)) for P in pts[1:]}
            for T in rng.sample([T for T in pts[1:] if E.mul(n - 1, T) is not None], 5):
                G = osc(E, n, T)
                md = model_data(E, n, T, G)
                if md is None:
                    continue
                u1, tn = md
                a, b = psi(E, n - 1, T), psi(E, n - 2, T)
                c, lam = -a % p, a * pow(b, -1, p) % p
                kappa = pow(a, n - 2, p) * pow(b, -n, p) % p
                total += 1
                if any(tn[u][1] != kappa * pow(u - u1, n, p) % p for u in range(p)):
                    continue
                ident += 1
                if n % 2:
                    cnt, _ = correlate(E, n, e, pts, s, T, G, n - 1)
                    tr = sum(m * zeta ** (j * k) for j in range(1, (n + 1) // 2) for k, m in enumerate(cnt))
                    diffs.append(dickson_count(p, n, lam, u1, c, tn) - p - round(tr.real))
        slack = (n - 1) * (n - 3) // 2 + n
        fine = ident == total and all(abs(d) <= slack for d in diffs)
        ok &= fine
        model = (f"; #affine - p - sum_j A^(j) in [{min(diffs)}, {max(diffs)}] (allowed +-{slack})"
                 if diffs else "")
        print(f"  n = {n}: norm identity with kappa = psi_(n-1)^(n-2) / psi_(n-2)^n {ident}/{total}"
              f"{model}  {'OK' if fine else 'FAIL'}")
    return ok


def main():
    rng = random.Random(55)
    levels = [2, 3, 4, 5, 6, 7, 8]
    ok1 = part1(rng, levels)
    ok2 = part2(rng, levels)
    ok3 = part3(rng, levels)
    ok4 = part4(rng, [3, 4, 5, 6, 7, 8])
    ok = ok1 and ok2 and ok3 and ok4
    print("ALL OK" if ok else "SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
