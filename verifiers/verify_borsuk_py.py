#!/usr/bin/env python3
"""Independent exact-rational verifier for Borsuk lens covers.

This verifier shares no code with the C++ engine in src/borsuk_cert.cpp.
It re-derives, with fractions.Fraction arithmetic only:

* cone inner-product bounds eta from exact extreme rays of the Voronoi
  (normal) cones of a generator set, enumerated by an exact double
  description procedure (cones related by a verified signed coordinate
  permutation are handled through one representative);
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


def eta_ceiling(gens, scale=1000000):
    """Ceiling (1/scale grid) of the true eta over all cones of gens."""
    best = Fraction(0)
    for r in cone_representatives(gens):
        rays = cone_extreme_rays(gens, r)
        norms = [dot(ray, ray) for ray in rays]
        for a in range(len(rays)):
            for b in range(a + 1, len(rays)):
                dt = dot(rays[a], rays[b])
                if dt >= 0:
                    continue
                val = (dt * dt) / (norms[a] * norms[b])
                need = -((-val.numerator * scale * scale) // val.denominator)
                k = math.isqrt(need)
                if k * k < need:
                    k += 1
                cand = Fraction(k, scale)
                if cand > best:
                    best = cand
    return best


def eta_claim_holds(gens, claim):
    if claim < 0:
        return False
    claim_sq = claim * claim
    for r in cone_representatives(gens):
        rays = cone_extreme_rays(gens, r)
        norms = [dot(ray, ray) for ray in rays]
        for a in range(len(rays)):
            for b in range(a + 1, len(rays)):
                dt = dot(rays[a], rays[b])
                if dt >= 0:
                    continue
                if dt * dt > claim_sq * norms[a] * norms[b]:
                    return False
    return True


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

def simplex_frame(d):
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
    # (a) Tanaka b(8) <= 86 calibration.
    r2_8 = Fraction(8, 18)
    rlo8, rup8 = radius_bounds(r2_8)
    t = Fraction(81, 200)
    eta_cap_claim = Fraction(7, 9)
    eta_low_claim = Fraction(61, 1000)
    cap_gens = simplex_frame(7)
    low_gens = axis_half_gens(7, Fraction(59, 25))
    au.check("tanaka.parts", len(cap_gens) + len(low_gens) == 86,
             f"cap cones={len(cap_gens)} low cones={len(low_gens)}")
    try:
        cap_eta = eta_ceiling(cap_gens)
        au.check("tanaka.cap_eta", cap_eta <= eta_cap_claim,
                 f"eta_cap(ceil)={cap_eta} (~{float(cap_eta):.9f}) <= 7/9")
    except Exception as exc:  # noqa: BLE001 - audit must report, not crash
        au.check("tanaka.cap_eta", False, f"error: {exc}")
    try:
        low_eta = eta_ceiling(low_gens)
        au.check("tanaka.low_eta", low_eta <= eta_low_claim,
                 f"mu(ceil)={low_eta} (~{float(low_eta):.9f}) <= 61/1000")
    except Exception as exc:  # noqa: BLE001
        au.check("tanaka.low_eta", False, f"error: {exc}")
    cap_bound = layer_bound(r2_8, t, rup8, eta_cap_claim, 64)
    au.check("tanaka.cap_bound", cap_bound < 1,
             f"cap d_sq <= {cap_bound} (~{float(cap_bound):.9f})")
    low_bound = layer_bound(r2_8, rlo8 - 1, t, eta_low_claim, 512)
    au.check("tanaka.low_bound", low_bound <= Fraction(599677, 600000) and low_bound < 1,
             f"low d_sq <= {low_bound} (~{float(low_bound):.9f}) <= 599677/600000 subdiv=512")
    # (b) Lassak-style simplex-frame cap sanity checks, n = 5..8.
    t_table = {5: Fraction(7, 20), 6: Fraction(3, 8), 7: Fraction(2, 5), 8: Fraction(81, 200)}
    for n in range(5, 9):
        r2 = Fraction(n, 2 * (n + 1))
        _, rup = radius_bounds(r2)
        claim = Fraction(n - 1, n + 1)
        gens = simplex_frame(n - 1)
        try:
            eta = eta_ceiling(gens)
            au.check(f"lassak.eta.n{n}", eta <= claim, f"eta(ceil)={eta} (~{float(eta):.9f}) <= {claim}")
        except Exception as exc:  # noqa: BLE001
            au.check(f"lassak.eta.n{n}", False, f"error: {exc}")
        bound = layer_bound(r2, t_table[n], rup, claim, 128)
        au.check(f"lassak.cap.n{n}", bound < 1, f"cap d_sq <= {bound} (~{float(bound):.9f}) at t={t_table[n]}")
        witness = 4 * r2
        au.check(f"lassak.onepiece_witness.n{n}", witness > 1 and 2 * r2 < 1,
                 f"4R^2={witness} > 1 (antipodal slice pair in the lens)")
    # (c) Negative mutation controls.
    bad_t_bound = layer_bound(r2_8, rlo8 - 1, Fraction(1, 2), eta_low_claim, 256)
    au.check("mutation.t_half", not (bad_t_bound < 1),
             f"t=1/2 low bound={bad_t_bound} (~{float(bad_t_bound):.9f}) >= 1 (rejected)")
    bad_mu_bound = layer_bound(r2_8, rlo8 - 1, t, Fraction(1, 10), 256)
    au.check("mutation.mu_weak", not (bad_mu_bound < 1),
             f"mu=1/10 low bound={bad_mu_bound} (~{float(bad_mu_bound):.9f}) >= 1 (rejected)")
    try:
        bad_gens = axis_half_gens(7, Fraction(1, 2))
        bad_eta = eta_ceiling(bad_gens)
        bad_a_bound = layer_bound(r2_8, rlo8 - 1, t, bad_eta, 256)
        au.check("mutation.a_half", not (bad_a_bound < 1),
                 f"a=1/2 eta(ceil)={bad_eta} (~{float(bad_eta):.9f}) low bound={bad_a_bound} "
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
        key = role + "_generators"
        if key not in cert:
            fail(f"missing {key}")
            continue
        gens = [[_rat_from_pair(c) for c in g] for g in cert[key]]
        if len(gens) != int(layer["cones"]):
            fail(f"{role}: cone count mismatch")
        total += len(gens)
        for g in gens:
            if len(g) != dim - 1:
                fail(f"{role}: generator dimension mismatch")
                break
            if all(x == 0 for x in g):
                fail(f"{role}: zero generator")
                break
        eta = _rat_from_pair(layer["eta"])
        zlo = _rat_from_pair(layer["z_lo"])
        zhi = _rat_from_pair(layer["z_hi"])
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
        try:
            if not eta_claim_holds(gens, eta):
                fail(f"{role}: claimed eta={eta} is below the true cone eta")
        except Exception as exc:  # noqa: BLE001
            fail(f"{role}: eta verification error: {exc}")
            continue
        bound = layer_bound(r2, zlo, zhi, eta, int(layer["subdivisions"]))
        if not bound < 1:
            fail(f"{role}: independent bound {bound} (~{float(bound):.9f}) is not < 1")
        else:
            print(f"  layer {role}: cones={len(gens)} eta={eta} independent bound={bound} "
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
