#!/usr/bin/env python3
"""Independent exact-rational verifier for Borsuk lens covers.

This verifier shares no code with the C++ engine in src/borsuk_cert.cpp.
It re-derives, with fractions.Fraction arithmetic only:

* cone inner-product bounds eta from exact extreme rays of the Voronoi
  (normal) cones of a generator set, enumerated by an exact double
  description procedure (cones related by a verified signed coordinate
  permutation are handled through one representative), combined with the
  sound Axis Half-Angle certificate: if dot(r_k, w) > 0 for every extreme
  ray r_k and c_sq = min_k (r_k.w)^2 / (|r_k|^2 |w|^2), then every unit
  pair u, v in the cone satisfies u.v >= 2*c_sq - 1 (Cauchy-Schwarz on the
  components perpendicular to w), so eta = max(0, 1 - 2*c_sq) is a sound
  exact rational bound.  Pairwise ray dots alone do NOT bound a cone
  (counterexamples are gated in --audit).  True regular-simplex layers are
  handled by the exact closed form eta_reg_simplex(d) (see below), never by
  a rational generator set;
* squared-diameter bounds for horizontal layers of the Jung lens
  L_n = B(0,R) intersect B(R e_n, 1), R^2 = n / (2(n+1)), by exact rational
  subdivision (the quadratic part of the diameter bound is bilinear on each
  sub-rectangle, so its maximum is at a corner; square-root terms are
  bounded by rational ceiling square roots).

Modes:
  --audit          Tanaka / Lassak-style / mutation calibration gates.
  --cert FILE.json verify a WIN_*.json certificate from the C++ engine.

Exit status is 0 on PASS, 1 on FAIL.  "AUDIT PASS drift=0" is printed when
every calibration gate holds exactly.
"""

import argparse
import itertools
import json
import math
import sys
from fractions import Fraction


# --------------------------------------------------------------------------
# Small exact helpers
# --------------------------------------------------------------------------

def primitive_int_vector(vec):
    """Positive-scale a rational vector to a primitive integer vector."""
    den_lcm = 1
    for x in vec:
        den_lcm = den_lcm * x.denominator // math.gcd(den_lcm, x.denominator)
    ints = [int(x * den_lcm) for x in vec]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return tuple(Fraction(v) for v in ints)


def solve_square(mat, rhs):
    d = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(d)]
    for col in range(d):
        piv = None
        for r in range(col, d):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return [aug[i][d] for i in range(d)]


def first_independent_rows(rows, want):
    """Greedy exact selection of linearly independent rows."""
    basis = []  # list of [pivot_col, row] kept in reduced form
    chosen = []
    if not rows:
        return chosen
    d = len(rows[0])
    for idx, row in enumerate(rows):
        if len(chosen) >= want:
            break
        v = list(row)
        for piv, brow in basis:
            if v[piv] != 0:
                f = v[piv]
                v = [x - f * y for x, y in zip(v, brow)]
        piv = next((c for c in range(d) if v[c] != 0), None)
        if piv is None:
            continue
        pv = v[piv]
        v = [x / pv for x in v]
        for entry in basis:
            bp = entry[0]
            if entry[1][piv] != 0:
                f = entry[1][piv]
                entry[1] = [x - f * y for x, y in zip(entry[1], v)]
            _ = bp
        basis.append([piv, v])
        chosen.append(idx)
    return chosen


def dot(vec_a, vec_b):
    total = Fraction(0)
    for x, y in zip(vec_a, vec_b):
        total += x * y
    return total


# --------------------------------------------------------------------------
# Double description: extreme rays of one normal cone
# --------------------------------------------------------------------------

def cone_extreme_rays(gens, i):
    d = len(gens[i])
    others = [j for j in range(len(gens)) if j != i]
    if len(others) > 127:
        raise ValueError("too many generators for exact cone enumeration")

    def constraint(j):
        return [gens[i][k] - gens[j][k] for k in range(d)]

    gi = [float(x) for x in gens[i]]
    ni = math.sqrt(sum(x * x for x in gi)) or 1.0

    def order_key(j):
        gj = [float(x) for x in gens[j]]
        nj = math.sqrt(sum(x * x for x in gj)) or 1.0
        nd = sum(a * b for a, b in zip(gi, gj)) / (ni * nj)
        return (-nd, j)

    others.sort(key=order_key)
    rows = [constraint(j) for j in others]
    sel = first_independent_rows(rows, d)
    if len(sel) < d:
        raise ValueError("normal cone is not pointed")
    in_sel = set(sel)
    proc = sel + [t for t in range(len(rows)) if t not in in_sel]
    basis_mat = [rows[t] for t in sel]

    rays = []
    masks = []
    full = (1 << d) - 1
    for k in range(d):
        rhs = [Fraction(1) if t == k else Fraction(0) for t in range(d)]
        sol = solve_square(basis_mat, rhs)
        if sol is None:
            raise ValueError("singular initial cone")
        rays.append(primitive_int_vector(sol))
        masks.append(full ^ (1 << k))

    for step in range(d, len(proc)):
        a = rows[proc[step]]
        bit = 1 << step
        vals = [dot(a, r) for r in rays]
        pos = [t for t, v in enumerate(vals) if v > 0]
        neg = [t for t, v in enumerate(vals) if v < 0]
        zero = [t for t, v in enumerate(vals) if v == 0]
        new_rays = []
        new_masks = []
        seen = set()
        for t in pos + zero:
            new_rays.append(rays[t])
            seen.add(rays[t])
            new_masks.append(masks[t] | (bit if vals[t] == 0 else 0))
        for p in pos:
            for nn in neg:
                inter = masks[p] & masks[nn]
                adjacent = True
                for m in range(len(rays)):
                    if m == p or m == nn:
                        continue
                    if inter | masks[m] == masks[m] and masks[m] != inter:
                        adjacent = False
                        break
                if not adjacent:
                    continue
                cand = primitive_int_vector(
                    [vals[p] * rays[nn][k] - vals[nn] * rays[p][k] for k in range(d)]
                )
                if cand not in seen:
                    seen.add(cand)
                    new_rays.append(cand)
                    new_masks.append(inter | bit)
        rays, masks = new_rays, new_masks
        if not rays:
            break
    return rays


# --------------------------------------------------------------------------
# Signed-permutation orbits
# --------------------------------------------------------------------------

def _apply_signed_perm(vec, perm, signs):
    return tuple(signs[k] * vec[perm[k]] for k in range(len(vec)))


def find_signed_perm(gens, rep, target):
    d = len(gens[rep])
    abs_rep = [abs(x) for x in gens[rep]]
    abs_tar = [abs(x) for x in gens[target]]
    if sorted(abs_rep) != sorted(abs_tar):
        return None
    gen_set = set(tuple(g) for g in gens)
    perm = [-1] * d
    signs = [1] * d
    used = [False] * d
    state = {"tried": 0, "found": None}

    def dfs(k):
        if state["found"] is not None:
            return
        if k == d:
            state["tried"] += 1
            if state["tried"] > 20000:
                return
            for g in gens:
                if _apply_signed_perm(g, perm, signs) not in gen_set:
                    return
            state["found"] = (list(perm), list(signs))
            return
        for p in range(d):
            if used[p] or abs_rep[p] != abs_tar[k]:
                continue
            used[p] = True
            perm[k] = p
            signs[k] = 1 if gens[target][k] == gens[rep][p] else -1
            if gens[rep][p] == 0:
                signs[k] = 1
            dfs(k + 1)
            used[p] = False
            if state["found"] is not None:
                return

    dfs(0)
    return state["found"]


def cone_representatives(gens):
    reps = []
    for idx in range(len(gens)):
        for r in reps:
            if find_signed_perm(gens, r, idx) is not None:
                break
        else:
            reps.append(idx)
    return reps


def _axis_candidates(gens_i, rays):
    """Rational candidate axes for the half-angle certificate."""
    d = len(gens_i)
    cands = [tuple(gens_i)]
    if rays:
        cands.append(tuple(sum(r[k] for r in rays) for k in range(d)))
        cands.append(tuple(sum(r[k] / dot(r, r) for r in rays) for k in range(d)))
    seen = set()
    out = []
    for w in cands:
        if w not in seen and any(x != 0 for x in w):
            seen.add(w)
            out.append(w)
    return out


def axis_certificate(gens_i, rays, w):
    """Exact half-angle certificate for one cone along axis w.

    Returns (c_sq, eta_sound) with eta_sound = max(0, 1 - 2*c_sq), or None
    if some ray has dot(r, w) <= 0 (axis invalid for this cone).  For an
    empty cone (no rays) every bound is vacuous: returns (1, 0).
    """
    if not rays:
        return Fraction(1), Fraction(0)
    ww = dot(w, w)
    if ww == 0:
        return None
    c_sq = None
    for r in rays:
        dr = dot(r, w)
        if dr <= 0:
            return None
        val = (dr * dr) / (dot(r, r) * ww)
        if c_sq is None or val < c_sq:
            c_sq = val
    eta = 1 - 2 * c_sq
    return c_sq, (eta if eta > 0 else Fraction(0))


def best_axis_certificate(gens_i, rays):
    """Best (smallest eta) valid axis certificate among the candidates."""
    best = None
    for w in _axis_candidates(gens_i, rays):
        cert = axis_certificate(gens_i, rays, w)
        if cert is None:
            continue
        if best is None or cert[1] < best[1]:
            best = (cert[0], cert[1], w)
    return best


def eta_sound(gens):
    """Sound eta bound over all cones of gens via the half-angle certificate.

    Returns (eta, per_rep) where per_rep is a list of dicts with keys
    rep, eta, c_sq, axis.  Raises ValueError if some representative cone
    admits no valid axis (cannot certify).
    """
    per_rep = []
    best = Fraction(0)
    for r in cone_representatives(gens):
        rays = cone_extreme_rays(gens, r)
        cert = best_axis_certificate(gens[r], rays)
        if cert is None:
            raise ValueError(f"cone {r} admits no valid half-angle axis")
        c_sq, eta, w = cert
        per_rep.append({"rep": r, "eta": eta, "c_sq": c_sq, "axis": w, "rays": rays})
        if eta > best:
            best = eta
    return best, per_rep


def eta_claim_holds(gens, claim):
    """True iff the half-angle certificate proves eta <= claim for all cones."""
    if claim < 0:
        return False
    try:
        eta, _ = eta_sound(gens)
    except ValueError:
        return False
    return eta <= claim


def sqrt_ceiling_fraction(x, scale=1000000):
    if x <= 0:
        return Fraction(0)
    need = -((-x.numerator * scale * scale) // x.denominator)
    k = math.isqrt(need)
    if k * k < need:
        k += 1
    return Fraction(k, scale)


def eta_reg_simplex(d):
    """Exact worst-case eta for Voronoi cones of a true regular simplex in R^d.

    Extreme rays of one cone are the d rays omitting one vertex each; they
    are pairwise at cosine -1/d.  Balanced subset sums of rays attain
    -d/(d+2) (d even) resp. -sqrt((d-1)/(d+3)) (d odd), and these are the
    exact worst cases.  For odd d the value is irrational; the rational
    ceiling on a 10^6 grid is returned (a sound upper bound on eta).
    """
    if d % 2 == 0:
        return Fraction(d, d + 2)
    return sqrt_ceiling_fraction(Fraction(d - 1, d + 3))


# --------------------------------------------------------------------------
# Lens layer bound by exact rational subdivision
# --------------------------------------------------------------------------

def radius_bounds(r2):
    scale = 1000000
    need = (r2.numerator * scale * scale) // r2.denominator
    k = math.isqrt(need)
    rlo = Fraction(k, scale)
    rup = rlo if rlo * rlo == r2 else Fraction(k + 1, scale)
    return rlo, rup


def _sqrt_ceiling(x, scale=1000000):
    if x <= 0:
        return Fraction(0)
    need = -((-x.numerator * scale * scale) // x.denominator)
    k = math.isqrt(need)
    if k * k < need:
        k += 1
    return Fraction(k, scale)


def _branch_region(l, r, rlo, rup):
    # h(R,z) = 1 - 2R^2 + 2Rz = branch2(z) - branch1(z)
    r_star = min(max(r / 2, rlo), rup)
    h_max = 1 - 2 * r_star * r_star + 2 * r_star * r
    if h_max <= 0:
        return (2,)
    h_at_lo = 1 - 2 * rlo * rlo + 2 * rlo * l
    h_at_up = 1 - 2 * rup * rup + 2 * rup * l
    if min(h_at_lo, h_at_up) >= 0:
        return (1,)
    return (1, 2)


def _combo_sup(p, q, li, ri, lj, rj, r2, rlo, rup):
    best = None
    for z in (li, ri):
        for w in (lj, rj):
            if p == 1 and q == 1:
                v = 2 * r2 - 2 * z * w
            elif p == 2 and q == 1:
                rr = rup if z >= 0 else rlo
                v = 1 + 2 * rr * z - 2 * z * w
            elif p == 1 and q == 2:
                rr = rup if w >= 0 else rlo
                v = 1 + 2 * rr * w - 2 * z * w
            else:
                rr = min(max((z + w) / 2, rlo), rup)
                v = 2 - 2 * rr * rr + 2 * rr * (z + w) - 2 * z * w
            if best is None or v > best:
                best = v
    return best


def layer_bound(r2, lo, hi, eta, subdiv):
    rlo, rup = radius_bounds(r2)
    pts = set()
    for i in range(subdiv + 1):
        pts.add(lo + (hi - lo) * Fraction(i, subdiv))
    if lo < 0 < hi:
        pts.add(Fraction(0))
    rf = math.sqrt(float(r2))
    zc = rf - 1.0 / (2.0 * rf)
    base = math.floor(zc * 1000000)
    for kk in range(base - 1, base + 3):
        p = Fraction(kk, 1000000)
        if lo < p < hi:
            pts.add(p)
    pts = sorted(pts)
    intervals = []
    for i in range(len(pts) - 1):
        l, r = pts[i], pts[i + 1]
        min_z2 = Fraction(0) if l <= 0 <= r else min(l * l, r * r)
        b1 = r2 - min_z2
        if r < rlo:
            dist = rlo - r
        elif rup < l:
            dist = l - rup
        else:
            dist = Fraction(0)
        b2 = 1 - dist * dist
        ai = min(b1, b2)
        if ai < 0:
            ai = Fraction(0)
        intervals.append((l, r, _sqrt_ceiling(ai), _branch_region(l, r, rlo, rup)))
    eta_pos = eta if eta > 0 else Fraction(0)
    best = None
    for i in range(len(intervals)):
        li, ri, si, regi = intervals[i]
        for j in range(i, len(intervals)):
            lj, rj, sj, regj = intervals[j]
            sup_b = None
            for p in regi:
                for q in regj:
                    v = _combo_sup(p, q, li, ri, lj, rj, r2, rlo, rup)
                    if sup_b is None or v < sup_b:
                        sup_b = v
            cross = 2 * eta_pos * si * sj if eta_pos else Fraction(0)
            u = sup_b + cross
            if best is None or u > best:
                best = u
    return best


# --------------------------------------------------------------------------
# Generator families used by the audit (built independently of the C++ ones)
# --------------------------------------------------------------------------

def broken_simplex_frame(d):
    """{e_i} U {-(1,...,1)}: NOT a regular simplex (last vector has norm sqrt(d)).

    Kept only for the counterexample audit gates, where the sound certifier
    must produce a large eta on these cones.  Never used as a cover family.
    """
    gens = []
    for i in range(d):
        v = [Fraction(0)] * d
        v[i] = Fraction(1)
        gens.append(v)
    gens.append([Fraction(-1)] * d)
    return gens


def axis_half_gens(d, a):
    gens = []
    for i in range(d):
        for s in (a, -a):
            v = [Fraction(0)] * d
            v[i] = s
            gens.append(v)
    for signs in itertools.product([1, -1], repeat=d):
        prod = 1
        for s in signs:
            prod *= s
        if prod == 1:
            gens.append([Fraction(s) for s in signs])
    return gens


# --------------------------------------------------------------------------
# Audit
# --------------------------------------------------------------------------

class Audit:
    def __init__(self):
        self.ok = True

    def check(self, name, cond, detail=""):
        print(("[PASS] " if cond else "[FAIL] ") + name + ((" " + detail) if detail else ""))
        if not cond:
            self.ok = False


def run_audit():
    au = Audit()
    print("== Borsuk exact rational audit (independent Python verifier) ==")
    # (a) Tanaka b(8) <= 86 calibration, with sound certificates only.
    r2_8 = Fraction(8, 18)
    rlo8, rup8 = radius_bounds(r2_8)
    t = Fraction(81, 200)
    eta_cap_claim = Fraction(7, 9)
    eta_low_claim = Fraction(61, 1000)
    low_gens = axis_half_gens(7, Fraction(59, 25))
    au.check("tanaka.parts", 8 + len(low_gens) == 86,
             f"cap cones=8 (regular simplex, R^7) low cones={len(low_gens)}")
    eta_reg7 = eta_reg_simplex(7)
    au.check("tanaka.cap_eta", eta_reg7 == Fraction(774597, 1000000) and eta_reg7 <= eta_cap_claim,
             f"eta_reg_simplex(7)={eta_reg7} (~{float(eta_reg7):.9f}) <= 7/9")
    cap_bound = layer_bound(r2_8, t, rup8, eta_cap_claim, 64)
    au.check("tanaka.cap_bound", cap_bound < 1,
             f"cap d_sq <= {cap_bound} (~{float(cap_bound):.9f}) at claimed eta=7/9")
    try:
        low_eta, per_rep = eta_sound(low_gens)
        by_rep = {entry["rep"]: entry for entry in per_rep}
        axis_entry = by_rep.get(0)
        half_entry = by_rep.get(14)
        au.check("tanaka.axis_eta_sound",
                 axis_entry is not None and axis_entry["eta"] == Fraction(81, 1331)
                 and axis_entry["eta"] <= eta_low_claim,
                 f"axis cone eta_sound={axis_entry['eta'] if axis_entry else None} == 81/1331 <= 61/1000")
        au.check("tanaka.halfcube_eta_sound",
                 half_entry is not None and half_entry["eta"] == Fraction(2355, 9317),
                 f"half-cube cone eta_sound={half_entry['eta'] if half_entry else None} == 2355/9317 "
                 f"(~{float(half_entry['eta']):.9f}); the axis certificate does NOT recover mu=61/1000 "
                 f"for half-cube cones (pairwise ray value 255/4234 is not a sound cone bound)")
        au.check("tanaka.low_eta_sound_overall", low_eta == Fraction(2355, 9317),
                 f"overall sound eta={low_eta}")
    except Exception as exc:  # noqa: BLE001 - audit must report, not crash
        au.check("tanaka.low_eta_sound", False, f"error: {exc}")
    low_bound = layer_bound(r2_8, rlo8 - 1, t, eta_low_claim, 512)
    au.check("tanaka.low_bound_at_claimed_mu",
             low_bound <= Fraction(599677, 600000) and low_bound < 1,
             f"bound formula at claimed mu=61/1000: low d_sq <= {low_bound} "
             f"(~{float(low_bound):.9f}) <= 599677/600000 subdiv=512")
    # (b) Regular-simplex cap sanity checks, n = 5..8.
    t_table = {5: Fraction(7, 20), 6: Fraction(3, 8), 7: Fraction(2, 5), 8: Fraction(81, 200)}
    for n in range(5, 9):
        r2 = Fraction(n, 2 * (n + 1))
        _, rup = radius_bounds(r2)
        claim = Fraction(n - 1, n + 1)
        eta_reg = eta_reg_simplex(n - 1)
        au.check(f"regsimplex.eta.n{n}", eta_reg <= claim,
                 f"eta_reg_simplex({n - 1})={eta_reg} (~{float(eta_reg):.9f}) <= {claim}")
        bound = layer_bound(r2, t_table[n], rup, claim, 128)
        au.check(f"regsimplex.cap.n{n}", bound < 1,
                 f"cap d_sq <= {bound} (~{float(bound):.9f}) at t={t_table[n]}")
        witness = 4 * r2
        au.check(f"lassak.onepiece_witness.n{n}", witness > 1 and 2 * r2 < 1,
                 f"4R^2={witness} > 1 (antipodal slice pair in the lens)")
    # Counterexample gates: pairwise ray dots must NOT be used as a cone bound.
    try:
        broken3 = broken_simplex_frame(3)
        _, per_rep3 = eta_sound(broken3)
        eta_last3 = {e["rep"]: e["eta"] for e in per_rep3}.get(3)
        au.check("counterexample.broken_frame_d3", eta_last3 is not None and eta_last3 >= Fraction(87, 100),
                 f"sound eta on broken-frame cone C_3 (last generator) = {eta_last3} "
                 f"(~{float(eta_last3):.9f}) >= 87/100 (pairwise rays suggested 5/11)")
    except Exception as exc:  # noqa: BLE001
        au.check("counterexample.broken_frame_d3", False, f"error: {exc}")
    try:
        broken7 = broken_simplex_frame(7)
        _, per_rep7 = eta_sound(broken7)
        eta_last7 = {e["rep"]: e["eta"] for e in per_rep7}.get(7)
        au.check("counterexample.broken_frame_d7", eta_last7 is not None and eta_last7 >= Fraction(87, 100),
                 f"sound eta on broken-frame cone C_7 (last generator) = {eta_last7} "
                 f"(~{float(eta_last7):.9f}) >= 87/100 (pairwise rays suggested 9/55)")
    except Exception as exc:  # noqa: BLE001
        au.check("counterexample.broken_frame_d7", False, f"error: {exc}")
    eta_tetra = eta_reg_simplex(3)
    au.check("counterexample.regular_tetrahedron",
             eta_tetra == Fraction(577351, 1000000) and eta_tetra >= Fraction(577, 1000),
             f"eta_reg_simplex(3)={eta_tetra} (~{float(eta_tetra):.9f}) >= 577/1000")
    # (c) Negative mutation controls.
    bad_t_bound = layer_bound(r2_8, rlo8 - 1, Fraction(1, 2), eta_low_claim, 256)
    au.check("mutation.t_half", not (bad_t_bound < 1),
             f"t=1/2 low bound={bad_t_bound} (~{float(bad_t_bound):.9f}) >= 1 (rejected)")
    bad_mu_bound = layer_bound(r2_8, rlo8 - 1, t, Fraction(1, 10), 256)
    au.check("mutation.mu_weak", not (bad_mu_bound < 1),
             f"mu=1/10 low bound={bad_mu_bound} (~{float(bad_mu_bound):.9f}) >= 1 (rejected)")
    try:
        bad_gens = axis_half_gens(7, Fraction(1, 2))
        bad_eta, _ = eta_sound(bad_gens)
        bad_a_bound = layer_bound(r2_8, rlo8 - 1, t, bad_eta, 256)
        au.check("mutation.a_half", not (bad_a_bound < 1),
                 f"a=1/2 eta_sound={bad_eta} (~{float(bad_eta):.9f}) low bound={bad_a_bound} "
                 f"(~{float(bad_a_bound):.9f}) >= 1 (rejected)")
    except Exception as exc:  # noqa: BLE001
        au.check("mutation.a_half", False, f"error: {exc}")
    if au.ok:
        print("AUDIT PASS drift=0")
        return 0
    print("AUDIT FAIL drift=1")
    return 1


# --------------------------------------------------------------------------
# Certificate verification
# --------------------------------------------------------------------------

def _rat_from_pair(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def verify_cert(path):
    with open(path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    problems = []

    def fail(msg):
        problems.append(msg)

    if cert.get("kind") != "borsuk-rational-cover":
        fail("unexpected certificate kind")
        return problems, cert
    dim = int(cert["dim"])
    if dim < 4 or dim > 8:
        fail("dimension out of range")
        return problems, cert
    r2 = Fraction(dim, 2 * (dim + 1))
    if _rat_from_pair(cert["R2"]) != r2:
        fail("R2 does not match dim")
    rlo, rup = radius_bounds(r2)
    layers = cert["layer_bounds"]
    total = 0
    prev_hi = None
    for idx, layer in enumerate(layers):
        role = layer["role"]
        ltype = layer.get("type", "general")
        eta = _rat_from_pair(layer["eta"])
        zlo = _rat_from_pair(layer["z_lo"])
        zhi = _rat_from_pair(layer["z_hi"])
        cones = int(layer["cones"])
        if ltype == "regular_simplex":
            d = dim - 1
            if cones != d + 1:
                fail(f"{role}: regular simplex cone count mismatch")
            eta_reg = eta_reg_simplex(d)
            if eta < eta_reg:
                fail(f"{role}: claimed eta={eta} is below regular-simplex eta {eta_reg}")
            total += cones
            gens = None
            if cert.get(role + "_generators") is not None:
                fail(f"{role}: regular simplex layer must not carry generator vectors")
        elif ltype == "general":
            key = role + "_generators"
            if key not in cert or cert[key] is None:
                fail(f"missing {key}")
                continue
            gens = [[_rat_from_pair(c) for c in g] for g in cert[key]]
            if len(gens) != cones:
                fail(f"{role}: cone count mismatch")
            total += len(gens)
            for g in gens:
                if len(g) != dim - 1:
                    fail(f"{role}: generator dimension mismatch")
                    break
                if all(x == 0 for x in g):
                    fail(f"{role}: zero generator")
                    break
            # Witness-axis certificate check (sound proof supplied by the
            # certificate), plus an independent recomputation of eta_sound.
            try:
                witnesses = layer.get("eta_witness_axes")
                if witnesses is None or len(witnesses) != len(gens):
                    fail(f"{role}: missing or malformed eta_witness_axes")
                else:
                    eta_own, per_rep = eta_sound(gens)
                    if eta_own > eta:
                        fail(f"{role}: claimed eta={eta} is below sound eta {eta_own}")
                    for entry in per_rep:
                        rep = entry["rep"]
                        w = tuple(_rat_from_pair(c) for c in witnesses[rep])
                        if all(x == 0 for x in w):
                            fail(f"{role}: zero witness axis for generator {rep}")
                            break
                        cert_check = axis_certificate(gens[rep], entry["rays"], w)
                        if cert_check is None:
                            fail(f"{role}: witness axis for generator {rep} is invalid (some ray dot <= 0)")
                            break
                        c_sq, eta_w = cert_check
                        if eta_w > eta:
                            fail(f"{role}: witness axis for generator {rep} proves only eta {eta_w} > claimed {eta}")
                            break
            except Exception as exc:  # noqa: BLE001
                fail(f"{role}: eta verification error: {exc}")
                continue
        else:
            fail(f"{role}: unknown layer type {ltype!r}")
            continue
        if idx == 0 and zlo != rlo - 1:
            fail("first layer lo is not Rlo-1")
        if idx == len(layers) - 1 and zhi != rup:
            fail("last layer hi is not Rup")
        if prev_hi is not None and prev_hi != zlo:
            fail("layer intervals are not contiguous")
        if not zlo < zhi:
            fail(f"{role}: empty layer interval")
        prev_hi = zhi
        stated = Fraction(int(layer["bound_num"]), int(layer["bound_den"]))
        if not stated < 1:
            fail(f"{role}: stated bound is not < 1")
        bound = layer_bound(r2, zlo, zhi, eta, int(layer["subdivisions"]))
        if not bound < 1:
            fail(f"{role}: independent bound {bound} (~{float(bound):.9f}) is not < 1")
        else:
            print(f"  layer {role}: type={ltype} cones={cones} eta={eta} independent bound={bound} "
                  f"(~{float(bound):.9f}) subdivisions={layer['subdivisions']}")
    if total != int(cert["total_parts"]):
        fail("total_parts mismatch")
    if total != int(cert["target_parts"]):
        fail("total parts do not meet the stated target")
    return problems, cert


def main(argv=None):
    parser = argparse.ArgumentParser(description="Independent exact Borsuk cover verifier")
    parser.add_argument("--audit", action="store_true", help="run calibration audit")
    parser.add_argument("--cert", metavar="FILE", help="verify a WIN certificate JSON")
    parser.add_argument("--verify", dest="cert2", metavar="FILE", help="alias for --cert")
    args = parser.parse_args(argv)
    cert_path = args.cert or args.cert2
    if cert_path:
        print(f"verifying certificate {cert_path}")
        problems, cert = verify_cert(cert_path)
        if problems:
            for p in problems:
                print(f"[FAIL] {p}")
            print("CERT FAIL drift=1")
            return 1
        print(f"CERT PASS drift=0 dim={cert.get('dim')} total_parts={cert.get('total_parts')}")
        return 0
    if args.audit or not cert_path:
        return run_audit()
    return 2


if __name__ == "__main__":
    sys.exit(main())
