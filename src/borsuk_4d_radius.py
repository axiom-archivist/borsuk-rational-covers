#!/usr/bin/env python3
"""Track B: exact-rational explorer for 4D 5-part Borsuk covers.

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License

For a diameter-1 set in R^4 with Jung circumradius R (R^2 <= 2/5), the set
embeds in the lens B(0,R) intersect B(R e_4, 1).  Splitting the lens into
horizontal layers {z <= t} (and optionally a middle belt) and partitioning
the horizontal directions in R^3 into Voronoi cones gives 5-part covers at
squared circumradius values R^2 where every layer diameter bound is < 1.

Soundness (fixed after the pairwise-ray bug): cone inner-product bounds
eta in R^3 are computed by the Axis Half-Angle certificate over exact
brute-force extreme rays -- if dot(r_k, w) > 0 for every extreme ray r_k
and c_sq = min_k (r_k.w)^2 / (|r_k|^2 |w|^2), then every unit pair in the
cone has dot >= 2*c_sq - 1, so eta = max(0, 1 - 2*c_sq) is a sound exact
rational bound.  Pairwise ray dots alone do NOT bound a cone (see the
broken-frame counterexample gate in --audit).  The 4-cone layer used in
calibration is a TRUE regular tetrahedron, represented symbolically by its
exact eta_reg_simplex(3) = sqrt_ceiling(1/3) = 577351/1000000, never by the
non-regular frame {e_i} U {-(1,1,1)}.

Calibration (--audit), honestly recalibrated with the sound eta:
  * 1+4 and 4+1 regular-tetrahedron allocations certify at R^2 = 7/25
    (t = 11/50 resp. -11/50);
  * the same allocations are rejected at R^2 = 773/2500 and at R^2 = 2/5
    (a single-cut 1+4 cover cannot certify 773/2500: eta >= 1/sqrt(3)
    already forces the lower-layer bound above 1 there).
The search additionally explores 3-layer allocations and snapped spherical
code partitions, writing the best certified R^2 to best.json/SUMMARY.md.
Floating point is used only for screening.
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


# Exact eta for Voronoi cones of a true regular tetrahedron in R^3:
# eta_reg_simplex(3) = sqrt((3-1)/(3+3)) = sqrt(1/3), ceiling on 10^6 grid.
ETA_REG_TETRA = sqrt_ceiling(Fraction(1, 3))


# ---------------------------------------------------------------------------
# Exact cone eta in R^3: brute-force rays + Axis Half-Angle certificate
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


def _axis_candidates_3d(gen_i, rays):
    cands = [tuple(gen_i)]
    if rays:
        cands.append(tuple(sum(r[k] for r in rays) for k in range(3)))
        cands.append(tuple(sum(r[k] / dot(r, r) for r in rays) for k in range(3)))
    seen = set()
    out = []
    for w in cands:
        if w not in seen and any(x != 0 for x in w):
            seen.add(w)
            out.append(w)
    return out


def eta_sound_cone_3d(gens, i):
    """Sound eta bound for cone i via the Axis Half-Angle certificate.

    Returns 1 if the cone is non-pointed (contains a line, hence antipodal
    unit pairs) -- this covers every cone from <= 3 generators in R^3.
    Returns 0 for an empty cone.  Otherwise the minimum over candidate axes
    of max(0, 1 - 2*c_sq); 1 if no candidate axis is valid (conservative).
    """
    if len(gens) == 1:
        return Fraction(1)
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
    if not rays:
        return Fraction(0)
    best = None
    for w in _axis_candidates_3d(gi, rays):
        ww = dot(w, w)
        c_sq = None
        valid = True
        for r in rays:
            dr = dot(r, w)
            if dr <= 0:
                valid = False
                break
            val = (dr * dr) / (dot(r, r) * ww)
            if c_sq is None or val < c_sq:
                c_sq = val
        if not valid:
            continue
        eta = 1 - 2 * c_sq
        if eta < 0:
            eta = Fraction(0)
        if best is None or eta < best:
            best = eta
    return best if best is not None else Fraction(1)


def eta_sound_3d(gens):
    if len(gens) == 1:
        return Fraction(1)
    return max(eta_sound_cone_3d(gens, i) for i in range(len(gens)))


def eta_of_layer(gens):
    """gens=None denotes the symbolic regular-tetrahedron layer."""
    if gens is None:
        return ETA_REG_TETRA
    return eta_sound_3d(gens)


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


def certify_layers(r2, layers):
    """layers: list of dicts with label/gens/eta/lo/hi, bottom to top."""
    bounds = []
    all_ok = True
    for layer in layers:
        bound, subdiv = layer_bound_adaptive(r2, layer["lo"], layer["hi"], layer["eta"])
        bounds.append({"label": layer["label"], "bound": bound, "subdiv": subdiv,
                       "ok": bound < 1})
        if not bound < 1:
            all_ok = False
    return {"ok": all_ok, "bounds": bounds}


def _alloc_layers_2layer(r2, t, low_spec, cap_spec):
    """low_spec/cap_spec: (label, gens_or_None).  Returns layer dicts."""
    rlo, rup = radius_bounds(r2)
    return [
        {"label": low_spec[0], "gens": low_spec[1], "eta": eta_of_layer(low_spec[1]),
         "lo": rlo - 1, "hi": t},
        {"label": cap_spec[0], "gens": cap_spec[1], "eta": eta_of_layer(cap_spec[1]),
         "lo": t, "hi": rup},
    ]


# ---------------------------------------------------------------------------
# Generator families in R^3
# ---------------------------------------------------------------------------

def gens_single():
    return [(Fraction(1), Fraction(0), Fraction(0))]


def broken_frame_3d():
    """{e_i} U {-(1,1,1)}: NOT a regular tetrahedron (norms 1,1,1,sqrt(3)).

    Kept only for the counterexample audit gate.  Never a cover family.
    """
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


def gens_rotated_frame(seed, q=24):
    """Snapped rotation of the broken frame (a generic 4-point set; its eta
    is computed soundly from the actual snapped generators)."""
    rng = random.Random(seed)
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
    for v in broken_frame_3d():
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


_CODE4_BASE = None


def _code4_base():
    global _CODE4_BASE
    if _CODE4_BASE is None:
        _CODE4_BASE = gens_code(4, 20240, q=24)
    return _CODE4_BASE


def _shear(gens, s):
    return [(v[0] + s * v[1], v[1], v[2]) for v in gens]


def _weight(gens, wy, wz):
    return [(v[0], wy * v[1], wz * v[2]) for v in gens]


def family_pool(count, rng):
    """(label, generators_or_None) options; None = regular tetrahedron."""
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
        base = _code4_base()
        return [
            ("reg_tetra", None),
            ("code4", gens_code(4, rng.randrange(1 << 30), q=20)),
            ("sheared_code4", _shear(base, Fraction(1, 4))),
            ("sheared_code4-", _shear(base, Fraction(-1, 4))),
            ("weighted_code4", _weight(base, Fraction(3, 4), Fraction(5, 4))),
            ("rotated_frame", gens_rotated_frame(rng.randrange(1 << 30))),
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

def run_audit():
    ok = True

    def check(name, cond, detail=""):
        nonlocal ok
        print(("[PASS] " if cond else "[FAIL] ") + name + ((" " + detail) if detail else ""))
        if not cond:
            ok = False

    print("== 4D 5-part radius audit (exact rational, sound eta) ==")
    check("4d.regular_tetrahedron_eta",
          ETA_REG_TETRA == Fraction(577351, 1000000) and ETA_REG_TETRA >= Fraction(577, 1000),
          f"eta_reg_simplex(3)={ETA_REG_TETRA} (~{float(ETA_REG_TETRA):.9f}) >= 577/1000")
    broken = broken_frame_3d()
    eta_broken_last = eta_sound_cone_3d(broken, 3)
    check("4d.counterexample_broken_frame",
          eta_broken_last >= Fraction(87, 100),
          f"sound eta on broken-frame cone C_3 (last generator) = {eta_broken_last} "
          f"(~{float(eta_broken_last):.9f}) >= 87/100 (pairwise rays suggested 5/11)")
    r2_cal = Fraction(7, 25)
    allocs = [
        ("cap1+low4reg", Fraction(11, 50), ("single", gens_single()), ("reg_tetra", None)),
        ("cap4reg+low1", Fraction(-11, 50), ("reg_tetra", None), ("single", gens_single())),
    ]
    # allocs entries are (label, t, cap_spec, low_spec) with cap1+low4 first.
    for label, t, cap_spec, low_spec in allocs:
        layers = _alloc_layers_2layer(r2_cal, t, low_spec, cap_spec)
        res = certify_layers(r2_cal, layers)
        bounds_txt = ", ".join(
            f"{b['label']}={b['bound']} (~{float(b['bound']):.9f})" for b in res["bounds"])
        check(f"4d.calibration.{label}", res["ok"],
              f"R2=7/25 t={t}: {bounds_txt}")
        for r2_neg, r2_name in [(Fraction(773, 2500), "773/2500"), (Fraction(2, 5), "2/5")]:
            layers_neg = _alloc_layers_2layer(r2_neg, t, low_spec, cap_spec)
            res_neg = certify_layers(r2_neg, layers_neg)
            bounds_txt = ", ".join(
                f"{b['label']}={b['bound']} (~{float(b['bound']):.9f})" for b in res_neg["bounds"])
            check(f"4d.negative.{label}.R2={r2_name}", not res_neg["ok"],
                  f"R2={r2_name} rejected: {bounds_txt}")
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


def _layer_json(layer):
    if layer["gens"] is None:
        return {"label": layer["label"], "type": "regular_simplex", "d": 3,
                "eta": str(layer["eta"])}
    return {"label": layer["label"], "type": "general", "eta": str(layer["eta"]),
            "generators": [[rat_pair(x) for x in g] for g in layer["gens"]]}


def run_search(seconds, seed, out_dir, smoke=False):
    os.makedirs(out_dir, exist_ok=True)
    rng = random.Random(seed)
    deadline = time.time() + max(1, seconds)
    start = time.time()
    print(f"4d search seconds={seconds} seed={seed} out={out_dir} smoke={smoke}")
    r2_values = [Fraction(7, 25), Fraction(29, 100), Fraction(773, 2500), Fraction(8, 25),
                 Fraction(33, 100), Fraction(1, 3), Fraction(17, 50), Fraction(3, 8)]
    allocs_2 = [(4, 1), (1, 4), (3, 2), (2, 3)]  # (k_low, k_cap)
    allocs_3 = [(3, 1, 1), (1, 3, 1), (1, 1, 3), (1, 2, 2), (2, 2, 1), (2, 1, 2)]  # (low,mid,cap)
    eta_cache = {}

    def eta_of(gens):
        if gens is None:
            return ETA_REG_TETRA
        key = tuple(gens)
        if key not in eta_cache:
            eta_cache[key] = eta_sound_3d(gens)
        return eta_cache[key]

    best_r2 = None
    best_info = None
    near = []
    tried = 0
    exact_tried = 0

    def consider_exact(r2, layers, label):
        nonlocal best_r2, best_info, exact_tried
        exact_tried += 1
        res = certify_layers(r2, layers)
        if res["ok"] and (best_r2 is None or r2 > best_r2):
            best_r2 = r2
            best_info = {"label": label, "r2": str(r2),
                         "layers": [_layer_json(layer) for layer in layers],
                         "bounds": [str(b["bound"]) for b in res["bounds"]]}
            if r2 > Fraction(7, 25):
                win_path = os.path.join(out_dir, "WIN_4d_5parts.json")
                with open(win_path, "w", encoding="utf-8") as fh:
                    json.dump({"kind": "borsuk4d-5part", "R2": rat_pair(r2),
                               "label": label, "layers": best_info["layers"],
                               "bounds": best_info["bounds"]}, fh, indent=1)
                print(f"WIN 4d certified R2={r2} ({float(r2):.6f}) {label}")
        return res

    # Calibration candidates first (exact).
    for label, t, cap_spec, low_spec in (
        ("cap1+low4reg", Fraction(11, 50), ("single", gens_single()), ("reg_tetra", None)),
        ("cap4reg+low1", Fraction(-11, 50), ("reg_tetra", None), ("single", gens_single())),
    ):
        consider_exact(Fraction(7, 25), _alloc_layers_2layer(Fraction(7, 25), t, low_spec, cap_spec), label)

    last_progress = time.time()
    while time.time() < deadline:
        r2 = rng.choice(r2_values)
        rlo, rup = radius_bounds(r2)
        if rng.random() < 0.25:
            k_low, k_mid, k_cap = allocs_3[rng.randrange(len(allocs_3))]
            low_label, low_gens = rng.choice(family_pool(k_low, rng))
            mid_label, mid_gens = rng.choice(family_pool(k_mid, rng))
            cap_label, cap_gens = rng.choice(family_pool(k_cap, rng))
            ks = [rng.randrange(-45, 46), rng.randrange(-45, 46)]
            t1 = Fraction(min(ks), 100)
            t2 = Fraction(max(ks), 100)
            if t1 >= t2:
                continue
            layers = [
                {"label": low_label, "gens": low_gens, "eta": eta_of(low_gens), "lo": rlo - 1, "hi": t1},
                {"label": mid_label, "gens": mid_gens, "eta": eta_of(mid_gens), "lo": t1, "hi": t2},
                {"label": cap_label, "gens": cap_gens, "eta": eta_of(cap_gens), "lo": t2, "hi": rup},
            ]
            label = f"3layer alloc={k_low}+{k_mid}+{k_cap} low={low_label} mid={mid_label} cap={cap_label}"
        else:
            k_low, k_cap = allocs_2[rng.randrange(len(allocs_2))]
            low_label, low_gens = rng.choice(family_pool(k_low, rng))
            cap_label, cap_gens = rng.choice(family_pool(k_cap, rng))
            t = Fraction(rng.randrange(-45, 46), 100)
            t1 = t2 = t
            layers = [
                {"label": low_label, "gens": low_gens, "eta": eta_of(low_gens), "lo": rlo - 1, "hi": t},
                {"label": cap_label, "gens": cap_gens, "eta": eta_of(cap_gens), "lo": t, "hi": rup},
            ]
            label = f"alloc cap={k_cap}({cap_label}) low={k_low}({low_label})"
        r2f = float(r2)
        fb = 0.0
        for layer in layers:
            fb = max(fb, layer_sup_float(r2f, float(layer["lo"]), float(layer["hi"]),
                                         float(layer["eta"]), grid=61))
        tried += 1
        near.append((fb, f"{label} R2={r2} cuts={t1},{t2}"))
        near.sort(key=lambda x: x[0])
        del near[20:]
        if fb < 0.998:
            consider_exact(r2, layers, f"{label} R2={r2} cuts={t1},{t2}")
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
        fh.write("- Sound calibration R^2 = 7/25 (audit); R^2 = 773/2500 and 2/5 are rejected "
                 "for the 1+4 / 4+1 regular-tetrahedron allocations (see --audit)\n")
        fh.write("- All eta values are sound Axis Half-Angle bounds or the exact regular-simplex eta\n")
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
