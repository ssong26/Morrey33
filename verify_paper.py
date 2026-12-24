#!/usr/bin/env python3
"""Exact verification of every number used in the paper (needs sympy).

All arithmetic is rational.  Nothing here is floating point except printed decimals.
Part A: compressible example (base point diag(1,2,3)).
Part B: incompressible example (base point diag(1/4,1,4)).
        The scalars xi, eta of the paper are called u, v here; the sector coordinates
        rho, sigma are called X, Y.
Test fields are expanded as polynomials in eps whose coefficients are trigonometric
polynomials in two independent phases (X,Y), stored as {(m,n): coefficient of e^{i(mX+nY)}}.
"""
from fractions import Fraction as Q
import sympy as sp

R = sp.Rational
ORD = 4
OK = True


def check(name, cond, info=''):
    global OK
    OK &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name, info)


# ---------------------------------------------------------------- truncated series
class S:
    """sum_{k<=4} eps^k * (trigonometric polynomial with Gaussian rational coefficients)"""
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != (0, 0)}

    @staticmethod
    def c(v): return S({(0, 0, 0): (Q(v), Q(0))})

    def __add__(a, b):
        b = b if isinstance(b, S) else S.c(b)
        d = dict(a.d)
        for k, (p, q) in b.d.items():
            r = d.get(k, (0, 0)); d[k] = (r[0] + p, r[1] + q)
        return S(d)
    __radd__ = __add__

    def __neg__(a): return a*Q(-1)
    def __sub__(a, b): return a + (-b if isinstance(b, S) else S.c(-b))

    def __mul__(a, b):
        if not isinstance(b, S): return S({k: (p*b, q*b) for k, (p, q) in a.d.items()})
        d = {}
        for (o, m, n), (p, q) in a.d.items():
            for (o2, m2, n2), (r, s) in b.d.items():
                if o + o2 <= ORD:
                    k = (o + o2, m + m2, n + n2); z = d.get(k, (0, 0))
                    d[k] = (z[0] + p*r - q*s, z[1] + p*s + q*r)
        return S(d)
    __rmul__ = __mul__

    def mean(a):
        out = [a.d.get((o, 0, 0), (Q(0), Q(0))) for o in range(ORD + 1)]
        assert all(im == 0 for _, im in out)
        return [re for re, _ in out]


def cos(m, n): return S({(0, m, n): (Q(1, 2), Q(0)), (0, -m, -n): (Q(1, 2), Q(0))})
def sin(m, n): return S({(0, m, n): (Q(0), Q(-1, 2)), (0, -m, -n): (Q(0), Q(1, 2))})
def eps(k): return S({(k, 0, 0): (Q(1), Q(0))})


def mm(A, B): return [[A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] for j in range(3)] for i in range(3)]
def det(M): return (M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
                    + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]))
def diag(v): return [[S.c(v[i]) if i == j else S() for j in range(3)] for i in range(3)]
def norm2(M): return sum((M[i][j]*M[i][j] for i in range(3) for j in range(3)), S())
def cof(M):
    c = lambda i, j: (M[(i+1) % 3][(j+1) % 3]*M[(i+2) % 3][(j+2) % 3] - M[(i+1) % 3][(j+2) % 3]*M[(i+2) % 3][(j+1) % 3])
    return [[c(i, j) for j in range(3)] for i in range(3)]


def power_table(x, n=4):
    o = [S.c(1)]
    for _ in range(n): o.append(o[-1]*x)
    return o


# ================================================================ Part A
print('--- Part A: compressible')
d = sp.symbols('d1 d2 d3')
d1, d2, d3 = d
h = (d2 + 2*d3 + (d1**2 + d2**2 + d3**2)/2 + R(4, 3)*d1*d2 + R(149, 100)*d1*d3 + R(8, 5)*d2*d3
     - R(647, 1500)*d1**3 - R(149, 250)*d1**2*d2 - R(63, 100)*d1**2*d3 - R(847, 1500)*d1*d2**2
     - R(2, 5)*d2**3 - R(2, 5)*d2**2*d3
     + R(139655441, 364500000)*d1**4 + R(69729811, 182250000)*d1**3*d2 - R(302557, 9112500)*d1**3*d3
     + R(2032289, 15187500)*d1**2*d2**2 - R(44097569, 60750000)*d1**2*d2*d3 - R(32881703, 121500000)*d1**2*d3**2
     + R(2006477, 36450000)*d1*d2**3 - R(2231618, 3796875)*d1*d2**2*d3 - R(20777813, 60750000)*d1*d2*d3**2
     + R(352741, 18225000)*d1*d3**3 + R(13456303, 72900000)*d2**4 + R(1303903, 182250000)*d2**3*d3
     + R(1848719, 15187500)*d2**2*d3**2 + R(77415577, 182250000)*d2*d3**3 + R(90135689, 364500000)*d3**4)
L = [1 + d1, 2 + d2, 3 + d3]
g = [sp.diff(h, x) for x in d]
H = [[sp.diff(a, x) for x in d] for a in g]
z = {x: 0 for x in d}
m = [sp.sqrt(H[i][i]) for i in range(3)]
pairs = ((0, 1), (0, 2), (1, 2))
alpha = {(i, j): (L[i]*g[i] - L[j]*g[j])/(L[i]**2 - L[j]**2) for i, j in pairs}
Phi = {(i, j): m[i]*m[j] - H[i][j] + (g[i] + g[j])/(L[i] + L[j]) for i, j in pairs}
Psi = {(i, j): H[i][j] + (g[i] - g[j])/(L[i] - L[j]) - m[i]*m[j] for i, j in pairs}
nm = lambda p: f'{p[0]+1}{p[1]+1}'
val = lambda e: sp.nsimplify(sp.simplify(e.subs(z)))
check('h_ii(0)=1', all(val(H[i][i]) == 1 for i in range(3)))
for p in pairs:
    check('alpha' + nm(p) + '(0)>0', val(alpha[p]) > 0, val(alpha[p]))
    check('Psi' + nm(p) + '(0)>0', val(Psi[p]) > 0, val(Psi[p]))
check('Phi13(0)>0', val(Phi[0, 2]) > 0, val(Phi[0, 2]))
for p in ((0, 1), (1, 2)):
    f = Phi[p]
    check('Phi' + nm(p) + ' value and gradient vanish at 0', val(f) == 0 and all(val(sp.diff(f, x)) == 0 for x in d))
    M = sp.Matrix(3, 3, lambda i, j: val(sp.diff(f, d[i], d[j])))
    mins = [M[:k, :k].det() for k in (1, 2, 3)]
    check('Hessian of Phi' + nm(p) + ' positive definite at 0', all(x > 0 for x in mins), (M.tolist(), 'minors', mins, [float(x) for x in mins]))
# algebraic identity behind the criterion, for the four sign patterns
t = sp.symbols('t1:4', positive=True); mm_ = sp.symbols('m1:4', positive=True)
a_ = {p: sp.Symbol('a' + nm(p)) for p in pairs}; b_ = {p: sp.Symbol('b' + nm(p)) for p in pairs}; hh = {p: sp.Symbol('h' + nm(p)) for p in pairs}
for sg, kap, tab in (((1, 1, 1), (1, 1, 1), 'PPP'), ((1, -1, -1), (1, -1, -1), 'FFP'), ((1, 1, -1), (1, 1, -1), 'PFF'), ((1, -1, 1), (1, -1, 1), 'FPF')):
    lhs = sum(mm_[i]**2*t[i]**2 for i in range(3)) + 2*sum((hh[p] + b_[p])*sg[p[0]]*sg[p[1]]*t[p[0]]*t[p[1]] + a_[p]*t[p[0]]*t[p[1]] for p in pairs)
    c = {p: (hh[p] + b_[p] + a_[p] - mm_[p[0]]*mm_[p[1]]) if k == 'P' else (mm_[p[0]]*mm_[p[1]] - hh[p] - b_[p] + a_[p]) for p, k in zip(pairs, tab)}
    rhs = sum(kap[i]*mm_[i]*t[i] for i in range(3))**2 + 2*sum(c[p]*t[p[0]]*t[p[1]] for p in pairs)
    check(f'square decomposition, signs {sg}', sp.expand(lhs - rhs) == 0)

waves = [(1, (1, 0), (1, -1, 0), (1, 1, 0)), (1, (0, 1), (0, 1, -1), (0, 1, 1)),
         (2, (1, 1), (Q(1770827, 12181545), Q(-78055259, 243630900), Q(5402477, 36544635)), (1, 2, 1)),
         (2, (1, -1), (Q(-10570, 1047), Q(-149, 2200), Q(-51152, 5235)), (1, 0, -1))]


def average_A(waves):
    """Averages of h over a period, orders 0..4 in eps, split by the degree of the terms of h."""
    F = diag((1, 2, 3))
    for o, ph, a, b in waves:
        for i in range(3):
            for j in range(3): F[i][j] = F[i][j] + eps(o)*cos(*ph)*(Q(a[i])*Q(b[j]))
    C = mm([[F[j][i] for j in range(3)] for i in range(3)], F)
    dl = []
    for l0, oth in ((1, (4, 9)), (2, (1, 9)), (3, (1, 4))):
        mu = S.c(l0*l0); dp = -Q((oth[0] - l0*l0)*(oth[1] - l0*l0))
        for _ in range(ORD + 1):
            mu = mu - det([[C[i][j] - mu if i == j else C[i][j] for j in range(3)] for i in range(3)])*(1/dp)
        y = mu*Q(1, l0*l0) - 1; pw = power_table(y)   # sqrt(1+y)
        root = S.c(1) + pw[1]*Q(1, 2) + pw[2]*Q(-1, 8) + pw[3]*Q(1, 16) + pw[4]*Q(-5, 128)
        dl.append(root*Q(l0) - l0)
    check('product of stretches = det F to order 4', not ((dl[0] + 1)*(dl[1] + 2)*(dl[2] + 3) - det(F)).d)
    T = [power_table(x) for x in dl]
    bydeg = {k: [Q(0)]*5 for k in range(1, 5)}
    for (a, b, c), co in sp.Poly(h, *d).terms():
        av = (T[0][a]*T[1][b]*T[2][c]).mean(); q = Q(int(co.p), int(co.q))
        bydeg[a + b + c] = [x + q*y for x, y in zip(bydeg[a + b + c], av)]
    return bydeg, [sum(bydeg[k][o] for k in bydeg) for o in range(5)]


bydeg, tot = average_A(waves)
print('     order-4 contributions by degree of h:', {k: float(v[4]) for k, v in bydeg.items()})
check('average of h: orders 0-3 vanish, order 4 negative', not any(tot[:4]) and tot[4] == Q(-16491082008699631, 42088456129500000), (str(tot[4]), float(tot[4])))

# Remark on a simpler field: p_+ = 0, p_- = -t(1,0,1).  The coefficient of eps^4 is quadratic in t.
e4 = {}
for t_ in (0, 1, 10, Q(149, 15), -7):
    tot = average_A(waves[:2] + [(2, (1, -1), (-Q(t_), 0, -Q(t_)), (1, 0, -1))])[1]
    e4[t_] = tot[4]
    check(f'simpler field, t={t_}: orders 0-3 vanish, order 4 = t^2/200 - 149t/1500 + 391189/2000000',
          not any(tot[:4]) and tot[4] == Q(t_)**2/200 - Q(149, 1500)*t_ + Q(391189, 2000000), (str(tot[4]), float(tot[4])))
check('simpler field: values at t=10 and at the minimiser t=149/15',
      e4[10] == Q(-1786433, 6000000) and e4[Q(149, 15)] == Q(-5359699, 18000000) and e4[0] > 0)

# ================================================================ Part B
print('--- Part B: incompressible')
u, v = sp.symbols('u v')
G = R(255, 8)*u - R(2311, 256)*u**2 - R(4489, 256)*v**2 + R(589471, 130560)*u**3 + R(5190529, 130560)*u*v**2 + 18*u**4
x, y3 = sp.symbols('x z')
lam = [(1 + x)/4, 1/((1 + x)*(1 + y3)), 4*(1 + y3)]
I = sum(l**2 for l in lam) - R(273, 16); J = sum(l**-2 for l in lam) - R(273, 16)
ii, jj = sp.symbols('i j')
gij = G.subs({u: 8*(ii + jj)/255, v: 8*(ii - jj)/225}, simultaneous=True)
D = {k: sp.diff(gij, *k) for k in ((ii,), (jj,), (ii, ii), (ii, jj), (jj, jj))}
zz = {x: 0, y3: 0}


def Qf(tau, sg):
    """lower bound Q(tau) with |tau_k| = sg_k tau_k, as a function of (x,z)"""
    s1 = sum(lam[k]*sg[k]*tau[k] for k in range(3)); s2 = sum(sg[k]*tau[k]/lam[k] for k in range(3))
    p = 2*sum(lam[k]**2*tau[k] for k in range(3)); q = -2*sum(tau[k]/lam[k]**2 for k in range(3))
    e = 2*D[(ii,)]*s1**2 + 2*D[(jj,)]*s2**2 + D[(ii, ii)]*p**2 + 2*D[(ii, jj)]*p*q + D[(jj, jj)]*q**2
    return e.subs({ii: I, jj: J}, simultaneous=True)


check('G_i(0)=G_j(0)=1', D[(ii,)].subs({ii: 0, jj: 0}) == 1 and D[(jj,)].subs({ii: 0, jj: 0}) == 1)
E = {'12': (1, -1, 0), '13': (1, 0, -1), '23': (0, 1, -1)}
sgn = lambda w: tuple(int(sp.sign(k)) for k in w)
A = {k: Qf(w, sgn(w)) for k, w in E.items()}
check('A13(0)>0', A['13'].subs(zz) > 0, A['13'].subs(zz))
for k in ('12', '23'):
    f = A[k]
    check(f'A{k} value and gradient vanish', f.subs(zz) == 0 and all(sp.diff(f, s).subs(zz) == 0 for s in (x, y3)))
    M = sp.Matrix(2, 2, lambda i, j: sp.diff(f, (x, y3)[i], (x, y3)[j]).subs(zz))
    check(f'Hessian of A{k} positive definite', M[0, 0] > 0 and M.det() > 0, (M.tolist(), 'det', M.det(), float(M.det())))
X_, Y_ = sp.symbols('X Y')
for name, e, f in (('12,13', E['12'], E['13']), ('12,-23', E['12'], tuple(-k for k in E['23'])), ('13,23', E['13'], E['23'])):
    s = sgn([a + b for a, b in zip(e, f)])
    q0 = sp.expand(Qf([X_*a + Y_*b for a, b in zip(e, f)], s).subs(zz))
    check(f'cross coefficient 2B({name})>0', q0.coeff(X_, 1).coeff(Y_, 1) > 0, q0)

c1, b1 = (2, -1, 0), (Q(1, 2), 1, 0); c2, b2 = (0, 1, Q(-1, 2)), (0, 1, 2); c3, b3 = (-304, 0, -76), (Q(1, 2), 0, -2)
dot = lambda a, b: sum(Q(p)*Q(q) for p, q in zip(a, b))
check('c_k.b_k=0, b3=b1-b2, b1.c2=b3.c2=1, b1.c3=-152', dot(c1, b1) == dot(c2, b2) == dot(c3, b3) == 0 and dot(b1, c2) == dot(b3, c2) == 1
      and dot(b1, c3) == -152 and all(Q(p) - Q(q) == Q(r) for p, q, r in zip(b1, b2, b3)))
# cos(X - 152 eps^2 sin(X-Y)) = cos X + 152 eps^2 sin(X-Y) sin X + O(eps^4)
e1 = eps(1)*(cos(1, 0) + eps(2)*sin(1, -1)*sin(1, 0)*Q(152)); e2 = eps(1)*cos(0, 1); e3 = eps(2)*cos(1, -1)
sh = lambda e, c, b: [[(S.c(1) if i == j else S()) + e*(Q(c[i])*Q(b[j])) for j in range(3)] for i in range(3)]
FB = mm(mm(mm(diag((Q(1, 4), 1, 4)), sh(e1, c1, b1)), sh(e3, c3, b3)), sh(e2, c2, b2))
check('det = 1 to order 4', not (det(FB) - 1).d)
Is = norm2(FB) - Q(273, 16); Js = norm2(cof(FB)) - Q(273, 16)
U = (Is + Js)*Q(8, 255); V = (Is - Js)*Q(8, 225)
PU, PV = power_table(U), power_table(V); tot = [Q(0)]*5
for (a, b), co in sp.Poly(G, u, v).terms():
    av = (PU[a]*PV[b]).mean(); tot = [s + Q(int(co.p), int(co.q))*w for s, w in zip(tot, av)]
    print(f'     <u^{a} v^{b}> at order 4: {av[4]}   (lower orders {[str(w) for w in av[:4]]})')
check('average of G: orders 0-3 vanish, order 4 negative', not any(tot[:4]) and tot[4] == Q(-1539156199, 22195200), (str(tot[4]), float(tot[4])))
print('\nALL PASS' if OK else '\nSOMETHING FAILED')
