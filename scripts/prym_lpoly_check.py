"""
Numerical check of the Prym decomposition behind the autocorrelation identity
(pure Python, no dependencies; runs in about a minute: `python3 scripts/prym_lpoly_check.py`).

E : y^2 = f(x) = x^3 + a2 x^2 + a4 x + a6 over F_p, T = (t, yT) in E(F_p), yT != 0.
C_T : the double cover of E given by w^2 = y(U) * y(U+T). The function y * tau_T^* y has odd
order at exactly 8 points (3 zeros of y, 3 zeros of the shifted y, poles at O and -T), so C_T
has genus 5 and #C_T(F_{p^n}) = #E(F_{p^n}) + A_n(T), where A_n is the autocorrelation over
F_{p^n} computed by DIRECT point addition (not by the formula).

The script checks:
 1. L_C (degree 10) built from the traces for n = 1..5 predicts the trace for n = 6, which is
    compared with a direct count (a genuine genus-5 test; only where n = 6 is computed);
 2. L_E divides L_C; the quotient is L_Prym (degree 8);
 3. L_Prym = L(E_{inf,t} twisted by -1) * prod over Galois orbits of roots e of f
             (1 - b_e x^k + p^k x^{2k}),  k = [F_p(e):F_p],
    with b_e = chi_{p^k}(-1) chi_{p^k}(t-e) a_{p^k}(E_{e,t}); the traces of the genus-1 curves
    are computed INDEPENDENTLY, by direct character sums over x;
 4. the Prym traces agree for every computed n.
By Tate's isogeny theorem, 3 is the statement that Prym(C_T/E) is isogenous over F_p to the
product of these genus-1 factors (Weil restrictions for orbits of length k > 1).
"""
import random, sys

# ---------- the field F_{p^n} via Zech logarithms ----------
class GF:
    def __init__(self, p, n):
        self.p, self.n, self.q = p, n, p ** n
        self.m = self.q - 1
        rng = random.Random(12345 + 97 * p + n)
        while True:
            poly = [rng.randrange(p) for _ in range(n)]  # x^n = -(poly[0] + ...): store the lower coefficients
            if poly[0] == 0 and n > 1:
                continue
            exp = self._gen(poly)
            if exp is not None:
                break
        self.exp = exp
        self.log = {c: i for i, c in enumerate(exp)}
        p_ = p
        self.zech = [None] * self.m
        for k, c in enumerate(exp):
            d0 = c % p_
            c1 = c - d0 + (d0 + 1) % p_
            self.zech[k] = None if c1 == 0 else self.log[c1]
        self.h = self.m // 2

    def _gen(self, poly):
        p, n, q = self.p, self.n, self.q
        if n == 1:
            def order(c):
                x, k = c, 1
                while x != 1:
                    x = x * c % p; k += 1
                return k
            g = next(c for c in range(2, p) if order(c) == p - 1)
            exp, x = [], 1
            for _ in range(p - 1):
                exp.append(x)
                x = x * g % p
            return exp
        # x^n = -sum poly[i] x^i
        digits = [1] + [0] * (n - 1)
        exp = []
        for i in range(q - 1):
            code = 0
            for d in reversed(digits):
                code = code * p + d
            if i > 0 and code == 1:
                return None
            exp.append(code)
            top = digits[-1]
            digits = [0] + digits[:-1]
            if top:
                for j in range(n):
                    digits[j] = (digits[j] - top * poly[j]) % p
        code = 0
        for d in reversed(digits):
            code = code * p + d
        return exp if code == 1 else None

    # elements: discrete log in [0, m), or None for 0
    def const(self, c):
        c %= self.p
        return None if c == 0 else self.log[c]
    def mul(self, a, b):
        return None if a is None or b is None else (a + b) % self.m
    def inv(self, a):
        return (-a) % self.m
    def add(self, a, b):
        if a is None: return b
        if b is None: return a
        z = self.zech[(b - a) % self.m]
        return None if z is None else (a + z) % self.m
    def neg(self, a):
        return None if a is None else (a + self.h) % self.m
    def sub(self, a, b):
        return self.add(a, self.neg(b))
    def chi(self, a):
        return 0 if a is None else (1 if a % 2 == 0 else -1)
    def elements(self):
        yield None
        for i in range(self.m):
            yield i


def count_all(p, n, a2, a4, a6, t, yT):
    F = GF(p, n)
    A2, A4, A6, tt = F.const(a2), F.const(a4), F.const(a6), F.const(t)
    def f(x):
        x2 = F.mul(x, x)
        return F.add(F.add(F.add(F.mul(x2, x), F.mul(A2, x2)), F.mul(A4, x)), A6)
    def add_pt(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if F.add(y1, y2) is None:
                return None
            num = F.add(F.add(F.mul(F.const(3), F.mul(x1, x1)), F.mul(F.const(2), F.mul(A2, x1))), A4)
            lam = F.mul(num, F.inv(F.mul(F.const(2), y1)))
        else:
            lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
        x3 = F.sub(F.sub(F.sub(F.mul(lam, lam), A2), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)
    T = (tt, F.const(yT))
    pts, roots = [], []
    chi_tf = 0
    fx_cache = {}
    for x in F.elements():
        fx = f(x)
        fx_cache[x] = fx
        if fx is None:
            roots.append(x)
            pts.append((x, None))
        elif fx % 2 == 0:
            y = fx // 2
            pts.append((x, y)); pts.append((x, F.neg(y)))
        chi_tf += F.chi(F.mul(F.sub(x, tt), fx))
    NE = len(pts) + 1
    A = 0
    for U in pts:
        V = add_pt(U, T)
        if V is None:
            continue
        A += F.chi(U[1]) * F.chi(V[1])
    a_inf = -1 - chi_tf
    root_terms = []
    for e in roots:
        ge_b = F.add(A2, e)
        ge_c = F.add(A4, F.mul(e, F.add(A2, e)))
        s = 0
        for x in F.elements():
            g = F.add(F.add(F.mul(x, x), F.mul(ge_b, x)), ge_c)
            s += F.chi(F.mul(F.sub(x, tt), g))
        root_terms.append((e, F.chi(F.sub(tt, e)), -s))
    chim1 = F.chi(F.neg(0))
    return dict(q=F.q, NE=NE, A=A, a_inf=a_inf, roots=root_terms, chim1=chim1, F=F)


# ---------- polynomials ----------
def lpoly_from_traces(s, g, p):
    """L(x) = prod(1 - alpha x) of degree 2g from the traces s[1..g] and the functional equation."""
    c = [1] + [0] * (2 * g)
    for k in range(1, g + 1):
        acc = 0
        for i in range(1, k + 1):
            acc += s[i] * c[k - i]
        assert acc % k == 0, "Newton: non-integral coefficient"
        c[k] = -acc // k
    for k in range(g + 1, 2 * g + 1):
        c[k] = p ** (k - g) * c[2 * g - k]
    return c

def traces_from_lpoly(c, nmax):
    s = [0] * (nmax + 1)
    for k in range(1, nmax + 1):
        acc = k * (c[k] if k < len(c) else 0)
        for i in range(1, k):
            acc += s[i] * (c[k - i] if k - i < len(c) else 0)
        s[k] = -acc
    return s

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def pdiv(a, b):
    a = a[:]; qd = [0] * (len(a) - len(b) + 1)
    for i in range(len(qd) - 1, -1, -1):
        coef = a[i + len(b) - 1] // b[-1]
        assert coef * b[-1] == a[i + len(b) - 1]
        qd[i] = coef
        for j, y in enumerate(b):
            a[i + j] -= coef * y
    return qd, a


def froot_type(p, a2, a4, a6):
    r = [x for x in range(p) if (x ** 3 + a2 * x * x + a4 * x + a6) % p == 0]
    return len(r)

def analyse(p, a2, a4, a6, t, yT, nmax):
    data = {n: count_all(p, n, a2, a4, a6, t, yT) for n in range(1, nmax + 1)}
    sC = [0] * (nmax + 1); sE = [0] * (nmax + 1); sP_pred = [0] * (nmax + 1)
    for n, d in data.items():
        NC = d['NE'] + d['A']
        sC[n] = d['q'] + 1 - NC
        sE[n] = d['q'] + 1 - d['NE']
        sP_pred[n] = d['chim1'] * (d['a_inf'] + sum(ch * a for _, ch, a in d['roots']))
    LC = lpoly_from_traces(sC, 5, p)
    LE = [1, -sE[1], p]
    LP, rem = pdiv(LC, LE)
    # explicit product of the genus-1 factors
    fac = [1, -data[1]['chim1'] * data[1]['a_inf'], p]
    # Galois orbits of roots: the degree of e is the least k with e^(p^k) = e;
    # the factor of an orbit of degree k uses the data over F_{p^k}
    def degree(e, F):
        if e is None:
            return 1
        k = 1
        while (e * p ** k) % F.m != e:
            k += 1
        return k
    root_desc = []
    for k in range(1, min(nmax, 3) + 1):
        d = data[k]
        for e, ch, a in d['roots']:
            if degree(e, d['F']) == k:
                root_desc.append((k, d['chim1'] * ch * a))
    # one factor per orbit: an orbit has k conjugate roots with equal b
    used = {}
    for k, b in root_desc:
        used.setdefault(k, []).append(b)
    for k, bs in used.items():
        norbits = len(bs) // k
        bs_sorted = sorted(bs)
        # conjugate roots give equal b; take every k-th value
        for j in range(norbits):
            b = bs_sorted[j * k]
            poly = [0] * (2 * k + 1)
            poly[0] = 1; poly[k] = -b; poly[2 * k] = p ** k
            fac = pmul(fac, poly)
    sP_from_C = [0] + [sC[n] - sE[n] for n in range(1, nmax + 1)]
    pred6 = traces_from_lpoly(LC, nmax)
    return dict(LC=LC, LE=LE, LP=LP, rem_zero=all(v == 0 for v in rem), fac=fac,
                LP_eq_fac=(LP == fac), traces_C=sC[1:], traces_C_from_L=pred6[1:],
                prym_traces=sP_from_C[1:], prym_pred=sP_pred[1:],
                orbits=[(k, len(bs) // k) for k, bs in used.items()])


if __name__ == "__main__":
    rng = random.Random(7)
    plan = [(5, 6), (7, 6), (11, 5), (13, 5)]
    want_types = {0: "f irreducible (odd group order)", 1: "one root", 3: "three roots"}
    allok = True
    for p, nmax in plan:
        for rt in (0, 1, 3):
            for _ in range(2000):
                a2, a4, a6 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
                disc = (-4 * a2**3 * a6 + a2**2 * a4**2 + 18 * a2 * a4 * a6 - 4 * a4**3 - 27 * a6**2) % p
                if disc == 0 or froot_type(p, a2, a4, a6) != rt:
                    continue
                Ts = [(x, y) for x in range(p) for y in range(1, p)
                      if (y * y - (x**3 + a2 * x * x + a4 * x + a6)) % p == 0]
                if not Ts:
                    continue
                t, yT = rng.choice(Ts)
                break
            else:
                print(f"p={p}: no curve of type {rt}"); continue
            r = analyse(p, a2, a4, a6, t, yT, nmax)
            genus_ok = r['traces_C'] == r['traces_C_from_L']
            ok = r['rem_zero'] and r['LP_eq_fac'] and genus_ok and r['prym_traces'] == r['prym_pred']
            allok &= ok
            print(f"p={p:2d} n<= {nmax}  E: y^2=x^3+{a2}x^2+{a4}x+{a6}  T=({t},{yT})  [{want_types[rt]}]")
            print(f"   L_C   = {r['LC']}")
            print(f"   L_Prym= {r['LP']}  (L_E | L_C: {r['rem_zero']})")
            print(f"   product of factors = {r['fac']}   equal: {r['LP_eq_fac']}   root orbits (k, count): {r['orbits']}")
            print(f"   traces of C, direct   = {r['traces_C']}")
            print(f"   traces from L_C (g=5) = {r['traces_C_from_L']}   equal: {genus_ok}{' (n=6 is the genus test)' if nmax >= 6 else ' (tautological for n<=5)'}")
            print(f"   Prym traces: from C = {r['prym_traces']}, from genus-1 curves = {r['prym_pred']}")
            sys.stdout.flush()
    print("ALL CHECKS PASSED" if allok else "MISMATCHES FOUND")
