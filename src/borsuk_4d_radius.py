#!/usr/bin/env python3
"""Track B: exact-rational explorer for 4D 5-part Borsuk covers.

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License

For a diameter-1 set in R^4 with Jung circumradius R (R^2 <= 2/5), the set
embeds in the lens B(0,R) intersect B(R e_4, 1).  Splitting the lens into a
cap {z >= t} and a lower layer {z <= t} and partitioning the horizontal
directions in R^3 into Voronoi cones gives 5-part covers at squared
circumradius values R^2 where both layer diameter bounds are < 1.

This script searches two-layer 5-part allocations (1+4, 4+1, 2+3, 3+2) over
simplex-frame, sheared/weighted simplex, rotated simplex and snapped
spherical-code direction sets in R^3, with rational cut heights.  Cone
inner-product bounds eta in R^3 are computed by exact brute-force extreme
-ray enumeration (cross products of constraint pairs, checked exactly with
fractions.Fraction), and layer diameter bounds by the exact rational
subdivision method.  Floating point is used only for screening.

Calibration gates (--audit):
  * the 1+4 and 4+1 simplex-frame allocations certify at R^2 = 773/2500;
  * the same allocations are rejected at R^2 = 2/5 (negative control).
"""

import argparse
import json
import math
import os
import random
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

def primitive(vec):
    den = 1
    for x in vec:
        den = den * x.denominator // math.gcd(den, x.denominator)
    ints = [int(x * den) for x in vec]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return tuple(Fraction(v) for v in ints)


def dot(a, b):
    total = Fraction(0)
    for x, y in zip(a, b):
        total += x * y
    return total


def radius_bounds(r2):
    scale = 1000000
    need = (r2.numerator * scale * scale) // r2.denominator
    k = math.isqrt(need)
    lo = Fraction(k, scale)
    hi = lo if lo * lo == r2 else Fraction(k + 1, scale)
    return lo, hi


def sqrt_ceiling(x, scale=1000000):
    if x <= 0:
        return Fraction(0)
    need = -((-x.numerator * scale * scale) // x.denominator)
    k = math.isqrt(need)
    if k * k < need:
        k += 1
    return Fraction(k, scale)


# ---------------------------------------------------------------------------
# Exact cone eta in R^3 by brute-force ray enumeration
# ---------------------------------------------------------------------------

def cone_rays_3d(gens, i):
    gi = gens[i]
    rows = []
    for j, gj in enumerate(gens):
        if j != i:
            rows.append([gi[k] - gj[k] for k in range(3)])
    if not rows:
        return []
    rays = set()
    for a in range(len(rows)):
        for b in range(a + 1, len(rows)):
            u, v = rows[a], rows[b]
            r = (
                u[1] * v[2] - u[2] * v[1],
                u[2] * v[0] - u[0] * v[2],
                u[0] * v[1] - u[1] * v[0],
            )
            if r == (0, 0, 0):
                continue
            for sgn in (1, -1):
                cand = primitive([Fraction(sgn) * x for x in r])
                if all(dot(row, cand) >= 0 for row in rows):
                    rays.add(cand)
                    break
    return sorted(rays)


def _det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def eta_ceiling_3d(gens, scale=1000000):
    if len(gens) == 1:
        return Fraction(1)  # one cone = whole R^3, u.v >= -1
    best = Fraction(0)
    for i in range(len(gens)):
        # If this cone's constraint rows do not span R^3, the cone contains
        # a line through the origin, hence antipodal unit vectors, so its
        # eta is exactly 1.  (This covers generator counts <= 3 in R^3.)
        gi = gens[i]
        rows_i = [[gi[k] - gens[j][k] for k in range(3)] for j in range(len(gens)) if j != i]
        spanned = any(
            _det3(rows_i[a], rows_i[b], rows_i[c]) != 0
            for a in range(len(rows_i))
            for b in range(a + 1, len(rows_i))
            for c in range(b + 1, len(rows_i))
        )
        if not spanned:
            return Fraction(1)
        rays = cone_rays_3d(gens, i)
        norms = [dot(r, r) for r in rays]
        for a in range(len(rays)):
            for b in range(a + 1, len(rays)):
                dt = dot(rays[a], rays[b])
                if dt >= 0:
                    continue
                best = max(best, sqrt_ceiling((dt * dt) / (norms[a] * norms[b]), scale))
    return best


# ---------------------------------------------------------------------------
# Exact layer bound (rational subdivision, R^2 a parameter)
# ---------------------------------------------------------------------------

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


def _region(l, r, rlo, rup):
    r_star = min(max(r / 2, rlo), rup)
    if 1 - 2 * r_star * r_star + 2 * r_star * r <= 0:
        return (2,)
    if min(1 - 2 * rlo * rlo + 2 * rlo * l, 1 - 2 * rup * rup + 2 * rup * l) >= 0:
        return (1,)
    return (1, 2)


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
    ivs = []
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
        ai = min(b1, 1 - dist * dist)
        if ai < 0:
            ai = Fraction(0)
        ivs.append((l, r, sqrt_ceiling(ai), _region(l, r, rlo, rup)))
    eta_pos = eta if eta > 0 else Fraction(0)
    best = None
    for i in range(len(ivs)):
        li, ri, si, regi = ivs[i]
        for j in range(i, len(ivs)):
            lj, rj, sj, regj = ivs[j]
            sup_b = None
            for p in regi:
                for q in regj:
                    v = _combo_sup(p, q, li, ri, lj, rj, r2, rlo, rup)
                    if sup_b is None or v < sup_b:
                        sup_b = v
            u = sup_b + (2 * eta_pos * si * sj if eta_pos else Fraction(0))
            if best is None or u > best:
                best = u
    return best


def layer_bound_adaptive(r2, lo, hi, eta):
    best = None
    best_s = None
    for s in (128, 256, 512):
        b = layer_bound(r2, lo, hi, eta, s)
        if best is None or b < best:
            best, best_s = b, s
        if best < 1:
            break
    return best, best_s


def certify_candidate(r2, t, cap_gens, cap_eta, low_gens, low_eta):
    rlo, rup = radius_bounds(r2)
    cap_bound, cap_s = layer_bound_adaptive(r2, t, rup, cap_eta)
    low_bound, low_s = layer_bound_adaptive(r2, rlo - 1, t, low_eta)
    return {
        "ok": cap_bound < 1 and low_bound < 1,
        "cap_bound": cap_bound,
        "low_bound": low_bound,
        "cap_subdiv": cap_s,
        "low_subdiv": low_s,
    }


# ---------------------------------------------------------------------------
# Generator families in R^3
# ---------------------------------------------------------------------------

def gens_single():
    return [(Fraction(1), Fraction(0), Fraction(0))]


def gens_simplex():
    return [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(-1), Fraction(-1)),
    ]


def gens_pos_axes():
    return [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    ]


def gens_sheared_simplex(shear):
    out = []
    for v in gens_simplex():
        out.append((v[0] + shear * v[1], v[1], v[2]))
    return out


def gens_weighted_simplex(wy, wz):
    out = []
    for v in gens_simplex():
        out.append((v[0], wy * v[1], wz * v[2]))
    return out


def _snap(vec_f, q):
    return tuple(Fraction(round(x * q), q) for x in vec_f)


def gens_code(m, seed, q=20, steps=250):
    rng = random.Random(seed)
    pts = []
    for _ in range(m):
        while True:
            v = [rng.gauss(0.0, 1.0) for _ in range(3)]
            n2 = sum(x * x for x in v)
            if n2 > 0:
                break
        inv = 1.0 / math.sqrt(n2)
        pts.append([x * inv for x in v])
    for _step in range(steps):
        new_pts = []
        for i in range(m):
            force = [0.0, 0.0, 0.0]
            for j in range(m):
                if i == j:
                    continue
                dt = sum(pts[i][k] * pts[j][k] for k in range(3))
                denom = max(0.05, 1.0 - dt)
                w = 1.0 / (denom * denom)
                for k in range(3):
                    force[k] += w * (pts[i][k] - pts[j][k])
            radial = sum(force[k] * pts[i][k] for k in range(3))
            v = [pts[i][k] + 0.004 * (force[k] - radial * pts[i][k]) for k in range(3)]
            n2 = sum(x * x for x in v) or 1.0
            inv = 1.0 / math.sqrt(n2)
            new_pts.append([x * inv for x in v])
        pts = new_pts
    out = []
    seen = set()
    for p in pts:
        g = _snap(p, q)
        if all(x == 0 for x in g):
            g = (Fraction(1), Fraction(0), Fraction(0))
        if g in seen:
            g = (g[0] + Fraction(1, q), g[1], g[2])
        seen.add(g)
        out.append(g)
    return out


def gens_rotated_simplex(seed, q=24):
    rng = random.Random(seed)
    # Random rotation via a matrix with orthonormal columns (Gram-Schmidt).
    cols = []
    for _ in range(3):
        while True:
            v = [rng.gauss(0.0, 1.0) for _ in range(3)]
            for c in cols:
                d = sum(v[k] * c[k] for k in range(3))
                v = [v[k] - d * c[k] for k in range(3)]
            n2 = sum(x * x for x in v)
            if n2 > 1e-9:
                break
        inv = 1.0 / math.sqrt(n2)
        cols.append([x * inv for x in v])
    out = []
    seen = set()
    for v in gens_simplex():
        vf = [float(x) for x in v]
        rot = [sum(cols[k][row] * vf[k] for k in range(3)) for row in range(3)]
        g = _snap(rot, q)
        if all(x == 0 for x in g):
            g = (Fraction(1), Fraction(0), Fraction(0))
        if g in seen:
            g = (g[0] + Fraction(1, q), g[1], g[2])
        seen.add(g)
        out.append(g)
    return out


def family_pool(count, rng):
    """(label, generators) options with exactly `count` generators."""
    if count == 1:
        return [("single", gens_single())]
    if count == 2:
        return [("code2", gens_code(2, rng.randrange(1 << 30), q=20)),
                ("pos2", [(Fraction(1), Fraction(0), Fraction(0)),
                          (Fraction(0), Fraction(1), Fraction(0))])]
    if count == 3:
        return [("posaxes", gens_pos_axes()),
                ("code3", gens_code(3, rng.randrange(1 << 30), q=20))]
    if count == 4:
        return [
            ("simplex", gens_simplex()),
            ("sheared+1/4", gens_sheared_simplex(Fraction(1, 4))),
            ("sheared-1/4", gens_sheared_simplex(Fraction(-1, 4))),
            ("sheared+1/2", gens_sheared_simplex(Fraction(1, 2))),
            ("weighted(1,3/4,5/4)", gens_weighted_simplex(Fraction(3, 4), Fraction(5, 4))),
            ("weighted(1,5/4,3/4)", gens_weighted_simplex(Fraction(5, 4), Fraction(3, 4))),
            ("rotated", gens_rotated_simplex(rng.randrange(1 << 30))),
            ("code4", gens_code(4, rng.randrange(1 << 30), q=20)),
        ]
    return []


# ---------------------------------------------------------------------------
# Float screening
# ---------------------------------------------------------------------------

def layer_sup_float(r2f, lo, hi, eta_f, grid=81):
    rf = math.sqrt(r2f)

    def rho2(z):
        return max(min(r2f - z * z, 1.0 - (rf - z) ** 2), 0.0)

    zs = [lo + (hi - lo) * i / (grid - 1) for i in range(grid)]
    rs = [rho2(z) for z in zs]
    best = 0.0
    for i in range(grid):
        for j in range(grid):
            v = rs[i] + rs[j] + (zs[i] - zs[j]) ** 2 + 2.0 * eta_f * math.sqrt(rs[i] * rs[j])
            if v > best:
                best = v
    return best


# ---------------------------------------------------------------------------
# Audit
# ---------------------------------------------------------------------------

def run_audit(checks_out=None):
    ok = True

    def check(name, cond, detail=""):
        nonlocal ok
        print(("[PASS] " if cond else "[FAIL] ") + name + ((" " + detail) if detail else ""))
        if not cond:
            ok = False

    print("== 4D 5-part radius audit (exact rational) ==")
    r2_cal = Fraction(773, 2500)
    r2_neg = Fraction(2, 5)
    simplex = gens_simplex()
    eta_simplex = eta_ceiling_3d(simplex)
    check("4d.simplex_eta", eta_simplex <= Fraction(5, 11) + Fraction(1, 1000000),
          f"eta(ceil)={eta_simplex} (~{float(eta_simplex):.9f}) <= 5/11 (+1e-6 grid)")
    allocs = [
        ("cap1+low4", Fraction(1, 4), gens_single(), Fraction(1), simplex, eta_simplex),
        ("cap4+low1", Fraction(-1, 4), simplex, eta_simplex, gens_single(), Fraction(1)),
    ]
    for label, t, cap_g, cap_eta, low_g, low_eta in allocs:
        res = certify_candidate(r2_cal, t, cap_g, cap_eta, low_g, low_eta)
        check(f"4d.calibration.{label}", res["ok"],
              f"R2=773/2500 t={t} cap<={res['cap_bound']} (~{float(res['cap_bound']):.9f}) "
              f"low<={res['low_bound']} (~{float(res['low_bound']):.9f})")
        res_neg = certify_candidate(r2_neg, t, cap_g, cap_eta, low_g, low_eta)
        check(f"4d.negative.{label}", not res_neg["ok"],
              f"R2=2/5 rejected: cap<={res_neg['cap_bound']} (~{float(res_neg['cap_bound']):.9f}) "
              f"low<={res_neg['low_bound']} (~{float(res_neg['low_bound']):.9f})")
    if ok:
        print("AUDIT PASS drift=0")
    else:
        print("AUDIT FAIL drift=1")
    return ok


# ---------------------------------------------------------------------------
# Search
# ---------------------------------------------------------------------------

def rat_pair(fr):
    return [fr.numerator, fr.denominator]


def run_search(seconds, seed, out_dir, smoke=False):
    os.makedirs(out_dir, exist_ok=True)
    rng = random.Random(seed)
    deadline = time.time() + max(1, seconds)
    start = time.time()
    print(f"4d search seconds={seconds} seed={seed} out={out_dir} smoke={smoke}")
    r2_values = [Fraction(773, 2500), Fraction(31, 100), Fraction(8, 25), Fraction(33, 100),
                 Fraction(1, 3), Fraction(17, 50), Fraction(7, 20), Fraction(3, 8)]
    allocations = [(1, 4), (4, 1), (2, 3), (3, 2)]
    eta_cache = {}

    def eta_of(gens):
        key = tuple(gens)
        if key not in eta_cache:
            eta_cache[key] = eta_ceiling_3d(gens)
        return eta_cache[key]

    best_r2 = None
    best_info = None
    near = []
    tried = 0
    exact_tried = 0

    # Calibration candidates first (exact).
    simplex = gens_simplex()
    for label, t, cap_g, cap_eta, low_g, low_eta in (
        ("cap1+low4", Fraction(1, 4), gens_single(), Fraction(1), simplex, eta_of(simplex)),
        ("cap4+low1", Fraction(-1, 4), simplex, eta_of(simplex), gens_single(), Fraction(1)),
    ):
        res = certify_candidate(Fraction(773, 2500), t, cap_g, cap_eta, low_g, low_eta)
        exact_tried += 1
        if res["ok"]:
            cand = {"label": label, "t": str(t), "cap_bound": str(res["cap_bound"]),
                    "low_bound": str(res["low_bound"])}
            if best_r2 is None or Fraction(773, 2500) > best_r2:
                best_r2 = Fraction(773, 2500)
                best_info = cand

    last_progress = time.time()
    while time.time() < deadline:
        k_cap, k_low = allocations[rng.randrange(len(allocations))]
        cap_label, cap_gens = rng.choice(family_pool(k_cap, rng))
        low_label, low_gens = rng.choice(family_pool(k_low, rng))
        r2 = rng.choice(r2_values)
        t = Fraction(rng.randrange(-45, 46), 100)
        cap_eta = eta_of(cap_gens)
        low_eta = eta_of(low_gens)
        r2f = float(r2)
        rf = math.sqrt(r2f)
        rlo, rup = radius_bounds(r2)
        cap_f = layer_sup_float(r2f, float(t), float(rup), float(cap_eta), grid=61)
        low_f = layer_sup_float(r2f, float(rlo - 1), float(t), float(low_eta), grid=61)
        fb = max(cap_f, low_f)
        tried += 1
        label = f"alloc={k_cap}+{k_low} cap={cap_label} low={low_label} R2={r2} t={t}"
        near.append((fb, label))
        near.sort(key=lambda x: x[0])
        del near[20:]
        if fb < 0.998:
            exact_tried += 1
            res = certify_candidate(r2, t, cap_gens, cap_eta, low_gens, low_eta)
            if res["ok"] and (best_r2 is None or r2 > best_r2):
                best_r2 = r2
                best_info = {"label": label, "cap_bound": str(res["cap_bound"]),
                             "low_bound": str(res["low_bound"]),
                             "cap_generators": [[rat_pair(x) for x in g] for g in cap_gens],
                             "low_generators": [[rat_pair(x) for x in g] for g in low_gens],
                             "t": str(t)}
                if r2 > Fraction(773, 2500):
                    win_path = os.path.join(out_dir, "WIN_4d_5parts.json")
                    with open(win_path, "w", encoding="utf-8") as fh:
                        json.dump({"kind": "borsuk4d-5part", "R2": rat_pair(r2),
                                   "t": str(t), "label": label,
                                   "cap_bound": str(res["cap_bound"]),
                                   "low_bound": str(res["low_bound"]),
                                   "cap_generators": best_info["cap_generators"],
                                   "low_generators": best_info["low_generators"]}, fh, indent=1)
                    print(f"WIN 4d certified R2={r2} ({float(r2):.6f}) {label}")
        if time.time() - last_progress > 5.0:
            last_progress = time.time()
            with open(os.path.join(out_dir, "progress.json"), "w", encoding="utf-8") as fh:
                json.dump({"tried": tried, "exact_tried": exact_tried,
                           "best_certified_R2": str(best_r2) if best_r2 else None,
                           "elapsed_seconds": time.time() - start}, fh)
    elapsed = time.time() - start
    with open(os.path.join(out_dir, "progress.json"), "w", encoding="utf-8") as fh:
        json.dump({"tried": tried, "exact_tried": exact_tried,
                   "best_certified_R2": str(best_r2) if best_r2 else None,
                   "elapsed_seconds": elapsed}, fh)
    with open(os.path.join(out_dir, "best.json"), "w", encoding="utf-8") as fh:
        json.dump({"kind": "borsuk4d-best", "best_certified_R2": rat_pair(best_r2) if best_r2 else None,
                   "best": best_info}, fh, indent=1)
    with open(os.path.join(out_dir, "best_near_misses.json"), "w", encoding="utf-8") as fh:
        json.dump([{"float_bound": fb, "label": lab} for fb, lab in near], fh, indent=1)
    with open(os.path.join(out_dir, "SUMMARY.md"), "w", encoding="utf-8") as fh:
        fh.write("# 4D 5-part radius search summary\n\n")
        fh.write(f"- Seconds run = {elapsed:.3f}, candidates tried = {tried}, exact attempts = {exact_tried}\n")
        fh.write(f"- Best certified R^2 = {best_r2} (~{float(best_r2) if best_r2 else 0:.6f})\n")
        fh.write(f"- Calibration threshold = 773/2500 (~{773/2500:.6f}); Jung ceiling R^2 <= 2/5\n")
        if best_info:
            fh.write(f"- Best candidate: {best_info}\n")
        fh.write("\n## Closest near misses (float screening only)\n\n")
        for fb, lab in near:
            fh.write(f"- {fb} : {lab}\n")
    print(f"4d search done tried={tried} exact={exact_tried} best_R2={best_r2}")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description="4D Borsuk radius explorer (Track B)")
    parser.add_argument("--audit", action="store_true", help="run exact calibration audit")
    parser.add_argument("--smoke", action="store_true", help="audit plus a short search")
    parser.add_argument("--seconds", type=int, default=60)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--out", default="results4d")
    args = parser.parse_args(argv)
    if args.audit and not args.smoke:
        return 0 if run_audit() else 1
    if args.smoke:
        if not run_audit():
            return 1
        rc = run_search(min(args.seconds, 12) if args.seconds else 12, args.seed, args.out, smoke=True)
        print("SMOKE PASS" if rc == 0 else "SMOKE FAIL")
        return rc
    return run_search(args.seconds, args.seed, args.out)


if __name__ == "__main__":
    sys.exit(main())
