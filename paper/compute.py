"""Hermetic exact checks for the five-player path game G_B.

Game: path 1-2-3-4-5, endowments (B, 1, 1, 1, B), common utility
u(x) = 2x - x^2/2 on [0, 1] and x + 1/2 beyond, weights W below.

Every check uses exact rational arithmetic.  Best responses in the dynamics
are computed by brute-force enumeration of active sets, independently of the
closed form proved in the paper, and the two are compared on a grid.  The
lattice simulation at the end runs on integers with fixed seeds; it reports
observed frequencies and only confirms that they sit above the proved lower
bounds.  No file is read and no network is used.
"""
# Standard Library
import itertools
import random
from fractions import Fraction as Fr

# First Party
from ouropen_emit import Emitter

PLAYERS = (1, 2, 3, 4, 5)
NBR = {1: (2, ), 2: (1, 3), 3: (2, 4), 4: (3, 5), 5: (4, )}
EDGES = ((1, 2), (2, 3), (3, 4), (4, 5))
W = {
    (1, 2): Fr(1),
    (2, 1): Fr(3, 5),
    (2, 3): Fr(2, 5),
    (3, 2): Fr(1, 2),
    (3, 4): Fr(1, 2),
    (4, 3): Fr(8, 15),
    (4, 5): Fr(7, 15),
    (5, 4): Fr(1),
}
# ideal amounts a_ij = 3 w_ij - 1 of the three middle players
IDEAL = {(i, j): 3 * W[i, j] - 1 for i in (2, 3, 4) for j in NBR[i]}
S, P, R = IDEAL[2, 3], IDEAL[3, 2], IDEAL[4, 3]
# realized profiles (z12, z23, z34, z45)
PROF_A = (1 - S, S, 1 - P, P)
PROF_B = (1 - S, S, R, 1 - R)

ENDOWMENTS = (1, 10)  # input_param: leaf endowments B used in the checks
N_INITS = 40  # input_param: sampled initial profiles per event and B
N_TAU = 20  # input_param: sampled profiles of L for the stopping bound
N_P2 = 15  # input_param: sampled initial profiles per event for P2
N_PATH = 25  # input_param: sampled equilibria per B for the path check
N_POT = 100  # input_param: sampled feasible profiles per B for potential check
SEED = 20261218  # input_param: seed of the rational sampler
DEN = 1000  # input_param: denominator of sampled rational coordinates
U_STEP = 200  # input_param: grid denominator for the utility checks
CAP_STEP = 20  # input_param: grid denominator for neighbor proposals
LATTICE = 10**6  # input_param: lattice denominator of the simulation
MC_SEED = 1808  # input_param: base seed of the lattice simulation
MC_RUNS = {1: 150000, 10: 60000}  # input_param: simulated runs per B


def tfrac(x):
    """LaTeX form of an exact rational number."""
    x = Fr(x)
    if x.denominator == 1:
        return '%d' % x.numerator
    return '\\tfrac{%d}{%d}' % (x.numerator, x.denominator)


def beta(i, big):
    return Fr(big) if i in (1, 5) else Fr(1)


def u(x):
    return 2 * x - x * x / 2 if x <= 1 else x + Fr(1, 2)


def welfare(z):
    pairs = zip(EDGES, z)
    return sum((W[i, j] + W[j, i]) * u(x) for (i, j), x in pairs)


# Global ranking vector R = (12, 8, 8, 8, 7) and weighted potential Phi(f).
GLOBAL_RANK = {1: 12, 2: 8, 3: 8, 4: 8, 5: 7}
POT_ALPHA = {
    i: GLOBAL_RANK[i] * sum(GLOBAL_RANK[k] for k in NBR[i]) // 8
    for i in PLAYERS
}
POT_EDGE = {
    (i, j): GLOBAL_RANK[i] * GLOBAL_RANK[j] // 8
    for (i, j) in EDGES
}


def potential(f):
    """Exact weighted potential Phi(f) for the global-ranking game G_B."""
    return sum(POT_EDGE[ed] * u(x) for ed, x in zip(EDGES, profile(f)))


def br_closed(a, caps):
    (aj, ak), (cj, ck) = a, caps
    xj = min(cj, max(aj, 1 - ck))
    xk = min(ck, max(ak, 1 - cj))
    return (xj, xk)


def br_brute(w, caps, bud):
    """Unique maximizer of sum_j w_j (2 x_j - x_j^2/2) over
    0 <= x_j <= caps_j, sum_j x_j <= bud, by enumerating every active set.

    Valid when the feasible set lies in [0, 1]^d (asserted), where the
    utility is the quadratic branch.
    """
    d = len(w)
    assert all(min(c, bud) <= 1 for c in caps)
    best, arg = None, None
    for pat in itertools.product(('lo', 'hi', 'free'), repeat=d):
        for active in (False, True):
            free = [j for j in range(d) if pat[j] == 'free']
            x = [None] * d
            for j in range(d):
                if pat[j] == 'lo':
                    x[j] = Fr(0)
                elif pat[j] == 'hi':
                    x[j] = Fr(caps[j])
            if not active:
                for j in free:
                    x[j] = Fr(2)  # stationary point of 2x - x^2/2
            else:
                fixed = sum(x[j] for j in range(d) if pat[j] != 'free')
                if not free:
                    if fixed != bud:
                        continue
                else:
                    lam = (2 * len(free) - (bud - fixed)) / sum(
                        1 / w[j] for j in free)
                    for j in free:
                        x[j] = 2 - lam / w[j]
            if any(x[j] < 0 or x[j] > caps[j] for j in range(d)):
                continue
            if sum(x) > bud:
                continue
            val = sum(w[j] * (2 * x[j] - x[j] * x[j] / 2) for j in range(d))
            if best is None or val > best:
                best, arg = val, tuple(x)
    return arg


# --------------------------------------------------------------------------
# Exact dynamics (rational proposals, brute-force best responses)
# --------------------------------------------------------------------------
def make(f12, f21, f23, f32, f34, f43, f45, f54):
    return {
        (1, 2): f12,
        (2, 1): f21,
        (2, 3): f23,
        (3, 2): f32,
        (3, 4): f34,
        (4, 3): f43,
        (4, 5): f45,
        (5, 4): f54,
    }


def matched(z):
    return make(z[0], z[0], z[1], z[1], z[2], z[2], z[3], z[3])


def caps_of(f, i):
    return tuple(f[j, i] for j in NBR[i])


def realized(f, i):
    return tuple(min(f[i, j], f[j, i]) for j in NBR[i])


def best(f, i, big):
    caps = caps_of(f, i)
    if i in (1, 5):
        return br_brute((Fr(1), ), caps, beta(i, big))
    return br_brute(tuple(W[i, j] for j in NBR[i]),
                    tuple(min(c, 1) for c in caps), Fr(1))


def at_br(f, i, big):
    return realized(f, i) == best(f, i, big)


def move(f, i, big):
    g = dict(f)
    for j, x in zip(NBR[i], best(f, i, big)):
        g[i, j] = x
    return g


def profile(f):
    return tuple(min(f[i, j], f[j, i]) for i, j in EDGES)


def key(f):
    return tuple(sorted(f.items()))


def is_ne(f, big):
    return all(at_br(f, i, big) for i in PLAYERS)


def terminal_law(f, big, memo, stack, depth=0):
    """Exact law of the terminal realized profile under protocol P1."""
    k = key(f)
    if k in memo:
        return memo[k]
    assert k not in stack, 'cycle'
    assert depth < 200, 'depth'
    bad = [i for i in PLAYERS if not at_br(f, i, big)]
    if not bad:
        out = {profile(f): Fr(1)}
    else:
        out = {}
        stack.add(k)
        for i in bad:
            sub = terminal_law(move(f, i, big), big, memo, stack, depth + 1)
            for z, q in sub.items():
                out[z] = out.get(z, 0) + q / len(bad)
        stack.discard(k)
    memo[k] = out
    return out


def max_tau(f, big):
    """Longest P1 run from f (number of moves until nobody deviates)."""
    bad = [i for i in PLAYERS if not at_br(f, i, big)]
    if not bad:
        return 0
    return 1 + max(max_tau(move(f, i, big), big) for i in bad)


def scripted(f, order, big):
    """Apply the movers in order; None if a mover is not a deviator."""
    for i in order:
        if at_br(f, i, big):
            return None
        f = move(f, i, big)
    return f


def closure_profiles(f, big, limit=5000):
    """Realized profiles of every state reachable from f under P2."""
    seen, todo, profs = {key(f)}, [f], {profile(f)}
    while todo:
        g = todo.pop()
        for i in PLAYERS:
            h = move(g, i, big)
            if key(h) not in seen:
                seen.add(key(h))
                todo.append(h)
                profs.add(profile(h))
                assert len(seen) < limit
    return profs


def utility(f, i):
    return sum(W[i, j] * u(min(f[i, j], f[j, i])) for j in NBR[i])


def no_profitable_deviation(f, big, step):
    """No grid deviation of any single player raises that player's utility."""
    for i in PLAYERS:
        base = utility(f, i)
        bud = beta(i, big)
        pts = [Fr(k, step) for k in range(0, int(bud * step) + 1)]
        for dev in itertools.product(pts, repeat=len(NBR[i])):
            if sum(dev) > bud:
                continue
            g = dict(f)
            for j, x in zip(NBR[i], dev):
                g[i, j] = x
            if utility(g, i) > base:
                return False
    return True


# --------------------------------------------------------------------------
# Initial events and samplers
# --------------------------------------------------------------------------
def in_IA(f):
    return (f[2, 3] > P and f[4, 3] > 1 - P and f[3, 2] + f[3, 4] < 1
            and f[5, 4] > P and f[1, 2] > 1 - S)


def in_IB(f):
    return (f[3, 2] > S and f[3, 4] > R and f[2, 1] < 1 - S
            and f[1, 2] > 1 - S and f[4, 5] < 1 - R and f[5, 4] > 1 - R)


def in_L(f):
    return (f[2, 3] > P and f[3, 2] > S and f[3, 4] > R and f[4, 3] > 1 - S
            and f[1, 2] > 1 - S and f[5, 4] > P)


class Sampler:
    """Rational points of the initial events, from a seeded generator."""

    def __init__(self, seed, den):
        self.rng = random.Random(seed)
        self.den = den

    def rnd(self, lo, hi):
        """Random rational strictly inside (lo, hi)."""
        lo, hi = Fr(lo), Fr(hi)
        k = self.rng.randint(1, self.den - 1)
        return lo + (hi - lo) * Fr(k, self.den)

    def simplex2(self, cond):
        while True:
            x, y = self.rnd(0, 1), self.rnd(0, 1)
            if x + y <= 1 and cond(x, y):
                return x, y

    def any_profile(self, big):
        f21, f23 = self.simplex2(lambda x, y: True)
        f32, f34 = self.simplex2(lambda x, y: True)
        f43, f45 = self.simplex2(lambda x, y: True)
        return make(self.rnd(0, big), f21, f23, f32, f34, f43, f45,
                    self.rnd(0, big))

    def in_IA(self, big):
        f21, f23 = self.simplex2(lambda x, y: y > P)
        f32, f34 = self.simplex2(lambda x, y: x + y < 1)
        f43, f45 = self.simplex2(lambda x, y: x > 1 - P)
        return make(self.rnd(1 - S, big), f21, f23, f32, f34, f43, f45,
                    self.rnd(P, big))

    def in_IB(self, big):
        f21, f23 = self.simplex2(lambda x, y: x < 1 - S)
        f32, f34 = self.simplex2(lambda x, y: x > S and y > R)
        f43, f45 = self.simplex2(lambda x, y: y < 1 - R)
        return make(self.rnd(1 - S, big), f21, f23, f32, f34, f43, f45,
                    self.rnd(1 - R, big))

    def in_L(self, big):
        f21, f23 = self.simplex2(lambda x, y: y > P)
        f32, f34 = self.simplex2(lambda x, y: x > S and y > R)
        f43, f45 = self.simplex2(lambda x, y: x > 1 - S)
        return make(self.rnd(1 - S, big), f21, f23, f32, f34, f43, f45,
                    self.rnd(P, big))


# --------------------------------------------------------------------------
# Exact measures under the uniform initial law (polygon clipping)
# --------------------------------------------------------------------------
TRI = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1))]


def clip(poly, a, b, c):
    """Clip a convex polygon to the half-plane a x + b y >= c."""
    out = []
    n = len(poly)
    for t in range(n):
        p, q = poly[t], poly[(t + 1) % n]
        vp = a * p[0] + b * p[1] - c
        vq = a * q[0] + b * q[1] - c
        if vp >= 0:
            out.append(p)
        if (vp > 0 and vq < 0) or (vp < 0 and vq > 0):
            lam = vp / (vp - vq)
            out.append((p[0] + lam * (q[0] - p[0]),
                        p[1] + lam * (q[1] - p[1])))
    return out


def area(poly):
    if len(poly) < 3:
        return Fr(0)
    n = len(poly)
    s2 = sum(poly[t][0] * poly[(t + 1) % n][1]
             - poly[(t + 1) % n][0] * poly[t][1] for t in range(n))
    return abs(s2) / 2


def frac(*halfplanes):
    """Share of the triangle cut out by the given half-planes."""
    poly = TRI
    for hp in halfplanes:
        poly = clip(poly, *hp)
    return area(poly) / area(TRI)


def leaf(th, big):
    """Mass of (th, B] under the uniform law on [0, B]."""
    return 1 - Fr(th) / big


def mu_IA(big):
    return (frac((0, 1, P)) * frac((1, 0, 1 - P)) * frac((-1, -1, -1))
            * leaf(P, big) * leaf(1 - S, big))


def mu_IB(big):
    return (frac((1, 0, S), (0, 1, R)) * frac((-1, 0, -(1 - S)))
            * frac((0, -1, -(1 - R))) * leaf(1 - S, big) * leaf(1 - R, big))


def mu_L(big):
    return (frac((0, 1, P)) * frac((1, 0, S), (0, 1, R))
            * frac((1, 0, 1 - S)) * leaf(1 - S, big) * leaf(P, big))


# --------------------------------------------------------------------------
# Lattice simulation of protocol P1 (exact integer arithmetic)
# --------------------------------------------------------------------------
def lattice_tri(r, d):
    while True:
        x, y = r.randint(0, d), r.randint(0, d)
        if x + y <= d:
            return x, y


def run_p1(r, big, d):
    """One P1 run from a uniform lattice start; terminal realized profile."""
    si, pi, ri = int(S * d), int(P * d), int(R * d)
    f12, f54 = r.randint(0, big * d), r.randint(0, big * d)
    f21, f23 = lattice_tri(r, d)
    f32, f34 = lattice_tri(r, d)
    f43, f45 = lattice_tri(r, d)
    for _ in range(10000):
        b1 = f21
        b2 = (min(f12, max(d - si, d - f32)), min(f32, max(si, d - f12)))
        b3 = (min(f23, max(pi, d - f43)), min(f43, max(d - pi, d - f23)))
        b4 = (min(f34, max(ri, d - f54)), min(f54, max(d - ri, d - f34)))
        b5 = f45
        z12, z23 = min(f12, f21), min(f23, f32)
        z34, z45 = min(f34, f43), min(f45, f54)
        bad = []
        if z12 != b1:
            bad.append(1)
        if (z12, z23) != b2:
            bad.append(2)
        if (z23, z34) != b3:
            bad.append(3)
        if (z34, z45) != b4:
            bad.append(4)
        if z45 != b5:
            bad.append(5)
        if not bad:
            return (z12, z23, z34, z45)
        i = bad[r.randrange(len(bad))]
        if i == 1:
            f12 = b1
        elif i == 2:
            f21, f23 = b2
        elif i == 3:
            f32, f34 = b3
        elif i == 4:
            f43, f45 = b4
        else:
            f54 = b5
    raise RuntimeError('no termination')


def main():
    e = Emitter()

    # ---- 1. game data and the utility ------------------------------------
    e.check('weights_sum_to_one',
            all(sum(W[i, j] for j in NBR[i]) == 1 for i in PLAYERS))
    e.check('ideal_amounts',
            (S, P, R) == (Fr(1, 5), Fr(1, 2), Fr(3, 5))
            and IDEAL[2, 1] == 1 - S and IDEAL[3, 4] == 1 - P
            and IDEAL[4, 5] == 1 - R)
    grid = [Fr(k, U_STEP) for k in range(0, 3 * U_STEP + 1)]
    e.check('utility_nonneg_increasing_concave_on_grid',
            all(u(x) >= 0 for x in grid)
            and all(u(b) > u(a) for a, b in zip(grid, grid[1:]))
            and all(u(b) - u(a) >= u(c) - u(b)
                    for a, b, c in zip(grid, grid[1:], grid[2:])))
    e.emit('u_grid_points', len(grid),
           note='grid points of [0, 3] in the utility checks')
    e.emit('u_grid_step', U_STEP,
           note='input_param: grid denominator for the utility checks')

    # ---- 2. best responses: closed form against brute force --------------
    cap_grid = [Fr(k, CAP_STEP) for k in range(0, CAP_STEP + 1)]
    cap_grid += [Fr(3, 2), Fr(7)]
    ok = True
    cases = 0
    for i in (2, 3, 4):
        j, k = NBR[i]
        for cj in cap_grid:
            for ck in cap_grid:
                xb = br_brute((W[i, j], W[i, k]), (min(cj, 1), min(ck, 1)),
                              Fr(1))
                xc = br_closed((IDEAL[i, j], IDEAL[i, k]), (cj, ck))
                ok = ok and xb == xc
                cases += 1
    e.check('closed_form_best_response_equals_brute_force', ok)
    e.emit('br_cap_values', len(cap_grid),
           note='neighbor proposal values per coordinate')
    e.emit('br_cases', cases,
           note='(player, proposal pair) cases comparing the closed form')
    e.emit('cap_step', CAP_STEP,
           note='input_param: grid denominator for neighbor proposals')
    e.check('leaf_best_response_is_full_cap',
            all(br_brute((Fr(1), ), (c, ), Fr(big)) == (c, )
                for c in cap_grid[:CAP_STEP + 1] for big in (1, 3, 10)))

    # ---- 3. the two equilibria and their welfare -------------------------
    for big in ENDOWMENTS:
        e.check('matched_A_and_B_are_equilibria_B%d' % big,
                is_ne(matched(PROF_A), big) and is_ne(matched(PROF_B), big))
    wa, wb = welfare(PROF_A), welfare(PROF_B)
    e.check('welfare_values',
            wa == Fr(1831, 400) and wb == Fr(9, 2)
            and wa - wb == Fr(31, 400))
    e.emit('sw_A', wa, tex=tfrac(wa), note='social welfare of profile A')
    e.emit('sw_B', wb, tex=tfrac(wb), note='social welfare of profile B*')
    e.emit('sw_gap', wa - wb, tex=tfrac(wa - wb),
           note='welfare of A minus welfare of B*')
    for big in ENDOWMENTS:
        e.check('grid_deviations_never_improve_B%d' % big,
                no_profitable_deviation(matched(PROF_A), big, CAP_STEP)
                and no_profitable_deviation(matched(PROF_B), big, CAP_STEP))

    # ---- 4. protocol P1: exact trees from sampled initial profiles -------
    smp = Sampler(SEED, DEN)
    min_a, min_b = Fr(1), Fr(1)
    ok_a = ok_b = ok_l = True
    trees = 0
    for big in ENDOWMENTS:
        for _ in range(N_INITS):
            f = smp.in_IA(big)
            assert in_IA(f)
            law = terminal_law(f, big, {}, set())
            assert sum(law.values()) == 1
            min_a = min(min_a, law.get(PROF_A, Fr(0)))
            ok_a = ok_a and law.get(PROF_A, Fr(0)) >= Fr(1, 4)
            f = smp.in_IB(big)
            assert in_IB(f)
            law = terminal_law(f, big, {}, set())
            min_b = min(min_b, law.get(PROF_B, Fr(0)))
            ok_b = ok_b and law.get(PROF_B, Fr(0)) >= Fr(1, 3)
            f = smp.in_L(big)
            assert in_L(f)
            law = terminal_law(f, big, {}, set())
            ok_l = ok_l and law == {PROF_A: Fr(3, 8), PROF_B: Fr(5, 8)}
            trees += 3
    e.check('p1_tree_reaches_A_from_IA_with_prob_at_least_quarter', ok_a)
    e.check('p1_tree_reaches_B_from_IB_with_prob_at_least_third', ok_b)
    e.check('p1_tree_law_on_L_is_three_eighths_five_eighths', ok_l)
    e.emit('inits_per_event', N_INITS,
           note='input_param: sampled initial profiles per event and B')
    e.emit('p1_trees', trees, note='exact P1 trees expanded')
    e.emit('min_pA_on_IA', min_a, tex=tfrac(min_a),
           note='smallest exact P1 probability of A over sampled I_A')
    e.emit('min_pB_on_IB', min_b, tex=tfrac(min_b),
           note='smallest exact P1 probability of B* over sampled I_B')

    taus = [max_tau(smp.in_L(big), big) for big in ENDOWMENTS
            for _ in range(N_TAU)]
    e.check('p1_on_L_stops_within_four_moves', max(taus) <= 4)
    e.emit('tau_inits', len(taus), note='profiles of L in the stopping check')
    e.emit('max_tau_on_L', max(taus),
           note='longest P1 run observed from sampled profiles of L')

    ok_a = ok_b = True
    for big in ENDOWMENTS:
        for _ in range(N_INITS):
            f = smp.in_IA(big)
            for order in ((3, 4, 2), (3, 2, 4)):
                g = scripted(f, order, big)
                ok_a = ok_a and g is not None and is_ne(g, big) \
                    and profile(g) == PROF_A
            f = smp.in_IB(big)
            for order in ((2, 4), (4, 2)):
                g = scripted(f, order, big)
                ok_b = ok_b and g is not None and is_ne(g, big) \
                    and profile(g) == PROF_B
    e.check('scripted_orders_from_IA_end_at_A', ok_a)
    e.check('scripted_orders_from_IB_end_at_B', ok_b)

    # ---- 5. protocol P2: absorption ---------------------------------------
    ok_a = ok_b = True
    closures = 0
    for big in ENDOWMENTS:
        for _ in range(N_P2):
            f0 = smp.in_IA(big)
            for order in ((3, 4, 2), (3, 2, 4)):
                f = f0
                for i in order:
                    f = move(f, i, big)
                ok_a = ok_a and closure_profiles(f, big) == {PROF_A}
                closures += 1
            f0 = smp.in_IB(big)
            for order in ((2, 4), (4, 2)):
                f = f0
                for i in order:
                    f = move(f, i, big)
                ok_b = ok_b and closure_profiles(f, big) == {PROF_B}
                closures += 1
    e.check('p2_closure_keeps_profile_A', ok_a)
    e.check('p2_closure_keeps_profile_B', ok_b)
    e.emit('p2_closures', closures,
           note='P2 reachable sets enumerated after the entry moves')
    prob_a = 2 * Fr(1, len(PLAYERS))**3
    prob_b = 2 * Fr(1, len(PLAYERS))**2
    e.check('p2_entry_probabilities',
            prob_a == Fr(2, 125) and prob_b == Fr(2, 25))

    # ---- 6. path-connectedness construction on sampled equilibria --------
    ok = True
    points = 0
    for big in ENDOWMENTS:
        for _ in range(N_PATH):
            f = smp.any_profile(big)
            for _step in range(400):
                bad = [i for i in PLAYERS if not at_br(f, i, big)]
                if not bad:
                    break
                f = move(f, smp.rng.choice(bad), big)
            assert is_ne(f, big)
            m = matched(profile(f))
            mb = matched(PROF_B)
            for al in (Fr(0), Fr(1, 3), Fr(1, 2), Fr(9, 10), Fr(1)):
                g = {ed: al * f[ed] + (1 - al) * m[ed] for ed in f}
                ok = ok and is_ne(g, big) and profile(g) == profile(f)
                h = {ed: al * m[ed] + (1 - al) * mb[ed] for ed in f}
                ok = ok and is_ne(h, big)
                points += 2
    e.check('path_points_are_equilibria', ok)
    e.emit('path_points', points,
           note='points on connecting paths checked to be equilibria')

    # ---- 7. exact measures under the uniform initial law -----------------
    e.check('triangle_factor_areas',
            frac((0, 1, P)) == (1 - P)**2 and frac((1, 0, 1 - P)) == P**2
            and frac((1, 0, S), (0, 1, R)) == (1 - S - R)**2
            and frac((-1, 0, -(1 - S))) == 1 - S**2
            and frac((0, -1, -(1 - R))) == 1 - R**2)
    e.check('measure_formulas',
            all(mu_IA(b) == Fr(1, 16) * (1 - Fr(1, 2 * b))
                * (1 - Fr(4, 5 * b))
                and mu_IB(b) == Fr(384, 15625) * (1 - Fr(4, 5 * b))
                * (1 - Fr(2, 5 * b))
                and mu_L(b) == Fr(1, 2500) * (1 - Fr(1, 2 * b))
                * (1 - Fr(4, 5 * b)) for b in ENDOWMENTS))
    lb_a = {b: mu_IA(b) / 4 for b in ENDOWMENTS}
    lb_b = {b: mu_IB(b) / 3 for b in ENDOWMENTS}
    e.check('uniform_endowment_bounds',
            lb_a[1] == Fr(1, 640) and lb_b[1] == Fr(384, 390625))
    for b in ENDOWMENTS:
        e.emit('mu_IA_B%d' % b, mu_IA(b), tex=tfrac(mu_IA(b)),
               note='uniform mass of I_A at this endowment')
        e.emit('mu_IB_B%d' % b, mu_IB(b), tex=tfrac(mu_IB(b)),
               note='uniform mass of I_B at this endowment')
        e.emit('mu_L_B%d' % b, mu_L(b), tex=tfrac(mu_L(b)),
               note='uniform mass of L at this endowment')
        e.emit('lb_A_B%d' % b, lb_a[b], tex=tfrac(lb_a[b]),
               note='proved P1 lower bound for the atom at SW(A)')
        e.emit('lb_B_B%d' % b, lb_b[b], tex=tfrac(lb_b[b]),
               note='proved P1 lower bound for the atom at SW(B*)')
        # Exact downward truncation to 3 decimal places in rational arithmetic
        # so displayed percentages remain valid lower bounds (outward rounding).
        lb_a_trunc = (100000 * lb_a[b]).numerator // (100000 * lb_a[b]).denominator
        lb_b_trunc = (100000 * lb_b[b]).numerator // (100000 * lb_b[b]).denominator
        e.check('downward_truncation_valid_B%d' % b,
                Fr(lb_a_trunc, 100000) <= lb_a[b]
                and Fr(lb_b_trunc, 100000) <= lb_b[b])
        e.emit('lb_A_pct_B%d' % b, Fr(lb_a_trunc, 1000),
               tex='%d.%03d' % (lb_a_trunc // 1000, lb_a_trunc % 1000),
               note='P1 lower bound for the atom at SW(A), in percent, '
               'truncated downward to three decimal places')
        e.emit('lb_B_pct_B%d' % b, Fr(lb_b_trunc, 1000),
               tex='%d.%03d' % (lb_b_trunc // 1000, lb_b_trunc % 1000),
               note='P1 lower bound for the atom at SW(B*), in percent, '
               'truncated downward to three decimal places')
        e.emit('p2_lb_A_B%d' % b, prob_a * mu_IA(b),
               tex=tfrac(prob_a * mu_IA(b)),
               note='proved P2 lower bound for the atom at SW(A)')
        e.emit('p2_lb_B_B%d' % b, prob_b * mu_IB(b),
               tex=tfrac(prob_b * mu_IB(b)),
               note='proved P2 lower bound for the atom at SW(B*)')

    # ---- 8. weighted potential and finite-alphabet P1 stopping -----------
    e.check('global_ranking_weights_exact',
            all(W[i, j] == Fr(GLOBAL_RANK[j],
                              sum(GLOBAL_RANK[k] for k in NBR[i]))
                for i in PLAYERS for j in NBR[i]))
    e.check('weighted_potential_edge_symmetry',
            all(POT_ALPHA[i] * W[i, j] == POT_EDGE[i, j]
                and POT_ALPHA[j] * W[j, i] == POT_EDGE[i, j]
                for (i, j) in EDGES))
    pot_ok = True
    pot_runs = 0
    pot_steps = 0
    pot_max_steps = 0
    ideal_set = set(IDEAL.values())
    for big in ENDOWMENTS:
        for _ in range(N_POT):
            f = smp.any_profile(big)
            alphabet = ideal_set | {c for v in f.values() for c in (v, 1 - v)}
            pot_ok = pot_ok and (len(alphabet) <= 21)
            steps = 0
            while steps < 400:
                bad = [i for i in PLAYERS if not at_br(f, i, big)]
                if not bad:
                    break
                mover = smp.rng.choice(bad)
                f_next = move(f, mover, big)
                d_phi = potential(f_next) - potential(f)
                d_u = utility(f_next, mover) - utility(f, mover)
                pot_ok = (pot_ok and d_u > 0
                          and d_phi == POT_ALPHA[mover] * d_u
                          and all(v in alphabet for v in f_next.values()))
                f = f_next
                steps += 1
                pot_steps += 1
            pot_ok = pot_ok and is_ne(f, big)
            pot_runs += 1
            if steps > pot_max_steps:
                pot_max_steps = steps
    e.check('weighted_potential_ascent_and_finite_alphabet', pot_ok)
    e.emit('pot_inits_per_B', N_POT,
           note='input_param: unconstrained feasible starts per B for '
           'weighted-potential check')
    e.emit('pot_runs', pot_runs,
           note='unconstrained P1 trajectories checked for weighted '
           'potential ascent and finite-alphabet stopping')
    e.emit('pot_steps_checked', pot_steps,
           note='total P1 moves checked for exact weighted-potential identity '
           'and 21-value alphabet closure')
    e.emit('pot_max_steps', pot_max_steps,
           note='longest unconstrained P1 trajectory observed in potential '
           'check')

    # ---- 9. lattice simulation of P1 (observation, not proof) ------------
    d = LATTICE
    a_int = tuple(int(x * d) for x in PROF_A)
    b_int = tuple(int(x * d) for x in PROF_B)
    for b in ENDOWMENTS:
        n = MC_RUNS[b]
        r = random.Random(MC_SEED + b)
        ca = cb = 0
        for _ in range(n):
            z = run_p1(r, b, d)
            ca += z == a_int
            cb += z == b_int
        e.check('simulated_frequencies_exceed_proved_bounds_B%d' % b,
                Fr(ca, n) >= lb_a[b] and Fr(cb, n) >= lb_b[b])
        e.emit('mc_runs_B%d' % b, n,
               note='input_param: simulated P1 runs at this endowment')
        e.emit('mc_hits_A_B%d' % b, ca,
               note='simulated runs ending at profile A')
        e.emit('mc_hits_B_B%d' % b, cb,
               note='simulated runs ending at profile B*')
        e.emit('mc_freq_A_B%d' % b, 100 * ca / n, fmt='.2f',
               note='observed frequency of profile A in percent')
        e.emit('mc_freq_B_B%d' % b, 100 * cb / n, fmt='.2f',
               note='observed frequency of profile B* in percent')

    e.save()


if __name__ == '__main__':
    main()
