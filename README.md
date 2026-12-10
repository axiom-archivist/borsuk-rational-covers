# Exact Rational Borsuk Cover Discovery & Certification (n = 4–8)

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License

A dual-verified (C++17 `__int128` exact rational + independent Python
`fractions.Fraction`) discovery and certification engine for Borsuk-type
covers of the Jung lens in dimensions `n = 5, 6, 7, 8`, plus a 4D
circumradius explorer (Track B). This is a discovery repository: it
contains no Lean/Mathlib formalization and no compiled artefacts.

## Mathematical setup (self-contained)

For a diameter-1 set `X` in `R^n`, Jung's theorem gives `R_n^2 = n/(2(n+1))`
(`R_5^2 = 5/12`, `R_6^2 = 3/7`, `R_7^2 = 7/16`, `R_8^2 = 4/9`, `R_4^2 = 2/5`)
and, after placing a farthest point at `R_n e_n`, `X` embeds in the lens

```
L_n = B(0, R_n) ∩ B(R_n e_n, 1).
```

Write points as `x = (ξu, z)` with `u` a unit vector in `R^{n-1}`, `ξ ≥ 0`.
Membership in `L_n` gives `ξ² ≤ ρ(z)²` where
`ρ(z)² = min(R_n² − z², 1 − (R_n − z)²)`. For two points whose directions lie
in one cone with `u·v ≥ −η`,

```
‖x−y‖² ≤ ρ(z)² + ρ(w)² + (z−w)² + 2·max(0,η)·ρ(z)·ρ(w).        (*)
```

Standing upper-bound targets used by the search (from the project brief,
grounded in Tolmachev arXiv:2611.16775, Tanaka arXiv:2612.00805v1 /
PALOMAR-2026-12-10-000012, and Pullagurla doi:10.5281/zenodo.24829824):
`b(5) ≤ 12`, `b(6) ≤ 31`, `b(7) ≤ 45`, `b(8) ≤ 86`; the search targets are
one part below each (`11, 30, 44, 85`). No improvement is claimed by this
repository unless a `WIN_*.json` certificate is present in a workflow
artefact and dual-verified (see below).

## How certification works (exactly as implemented)

**Cones.** A generator set `G = {g_1,…,g_M}` in `R^d` (`d = n−1`) defines
Voronoi/normal cones `C_i = {u : u·g_i ≥ u·g_j ∀j}`, which cover `R^d`.
Each layer's directions are partitioned by these cones.

**Cone bound η — Axis Half-Angle certificate (sound).** Extremawise
*pairwise* inner products of extreme rays do **not** bound a cone:
positive combinations of rays can be far more obtuse than any ray pair
(counterexamples gated in the audits below). Instead, the engine
enumerates the exact extreme rays of `C_i` by double description and
certifies, for a rational axis `w` with `dot(r_k, w) > 0` for every
extreme ray `r_k` and `c_sq = min_k (r_k·w)² / (|r_k|² |w|²)`, that every
unit pair `u, v ∈ C_i` satisfies `u·v ≥ 2·c_sq − 1` (decompose along `w`;
the perpendicular parts are bounded by Cauchy–Schwarz, and
`u·ŵ ≥ √c_sq` for every cone point). Hence
`eta_i ≤ max(0, 1 − 2·c_sq)` with exact rational arithmetic and zero
square roots. Candidate axes are `g_i`, the sum of primitive rays, and
the `1/|r|²`-weighted ray sum; the best valid axis is used and stored as
a per-generator witness in certificates (`eta_witness_axes`), so the
independent verifier can re-check `dot(r_k, w) > 0` and
`1 − 2·c_sq ≤ eta` directly. Cones related by a signed coordinate
permutation verified to preserve `G` share one representative
computation (witness axes are transported by the same permutation).
Non-pointed cones (constraint rows not spanning) cannot be certified
this way and are rejected by the C++/Python engines (in Track B, R³
cones from ≤3 generators contain a line, hence have η = 1 exactly).

**Regular-simplex layers.** A true regular simplex in `R^d` (unit vectors
with pairwise dot `−1/d`) has `d+1` Voronoi cones whose extreme rays are
pairwise at cosine `−1/d`; balanced subset sums of rays attain the exact
worst case

```
eta_reg_simplex(d) = d/(d+2)                 (d even: d=4 → 2/3, d=6 → 3/4)
                   = sqrt((d−1)/(d+3))       (d odd:  d=3 → √⅓, d=7 → √(3/5))
```

(odd `d`: rational ceiling on a `10⁶` grid, e.g. `577351/1000000`,
`774597/1000000 ≤ 7/9`). Such layers are represented symbolically in
certificates (`"type": "regular_simplex"`), never by the non-regular
frame `{e_i} ∪ {−(1,…,1)}` (whose last vector has norm `√d`); that frame
appears only in counterexample audit gates.

**Layer bound.** For a horizontal layer `z ∈ [lo,hi]` the engine bounds
`(*)` by rational subdivision of `[lo,hi]` (points include `0` and rational
brackets of the branch crossover `z_c = R − 1/(2R)`; `R` itself is bracketed
by rationals `R_lo ≤ R ≤ R_up` on a `10⁶` grid when irrational, and the
bottom/top of the lens are certified over `[R_lo−1, R_up]`). On each
sub-rectangle each branch combination
`branch_p(z) + branch_q(w) + (z−w)²` (`branch_1(z)=R²−z²`,
`branch_2(z)=1−R²+2Rz−z²`) simplifies to a bilinear expression (the `z²`
terms cancel) maximised exactly at a corner, with the `R`-dependence
maximised over `[R_lo,R_up]` in rational arithmetic; branch regions are
classified by exact sign tests on `branch_2 − branch_1 = 1 − 2R² + 2Rz`.
The square-root term uses rational ceiling square roots on a `10⁶` grid.
A bound `< 1` therefore certifies squared diameter `< 1` in that layer.

Floating point is used only to *find* candidates (screening); certificates
are issued only after both exact ingredients pass.

## Calibration gates (`--audit`, must print `AUDIT PASS drift=0`)

Both implementations (`src/borsuk_cert.cpp` and
`verifiers/verify_borsuk_py.py`, zero shared code) check:

1. **Tanaka `b(8) ≤ 86` parameters (with an honest caveat).** `R_8 = 2/3`,
   cut `t = 81/200`; upper cap: 8 true regular-simplex cones in `R⁷` with
   `eta_reg_simplex(7) = 774597/1000000 ≤ 7/9`, and the cap bound at the
   claimed `η = 7/9` is `< 1` (≈ `0.997048`). Lower layer: 78 cones
   `{±(59/25)e_i} ∪ H_7` (`H_7` = product-`+1` half-cube vertices). The
   Axis Half-Angle certificate gives, exactly:
   axis cones `eta_sound = 81/1331 ≈ 0.060856 ≤ 61/1000`;
   half-cube cones `eta_sound = 2355/9317 ≈ 0.252764`.
   So the axis certificate alone does **not** recover the claimed
   `μ = 61/1000` for half-cube cones (their pairwise ray value
   `255/4234 ≈ 0.060227` is not a sound cone bound in general — see the
   counterexample gates). The bound *formula* evaluated at the claimed
   `μ = 61/1000` gives `≤ 599677/600000` (512 subdivisions, computed
   `0.999216…`); this arithmetic is gated, but it is not by itself a
   certification of the half-cube cones at `μ = 61/1000`.
2. **Regular-simplex cap sanity for `n = 5,6,7,8`.** `eta_reg_simplex(n−1)`
   is `2/3, 707107/1000000, 3/4, 774597/1000000`, each `≤ (n−1)/(n+1)`, and
   the cap layer certifies `< 1` at `t = 7/20, 3/8, 2/5, 81/200`. Also the
   one-piece whole-lens witness pair `(±R e_1, 0)` has squared distance
   `4R² > 1` for each `n`, so a single cone for the whole lens cannot
   suffice.
3. **Counterexample gates (pairwise-ray bug).** On the broken frame
   `{e_i} ∪ {−1}` the sound certifier must (and does) output
   `eta_sound = 31/33 ≈ 0.939` on cone `C_3` in `R³` and `383/385 ≈ 0.995`
   on cone `C_7` in `R⁷` — both `≥ 87/100`, whereas pairwise ray dots
   suggested `5/11` resp. `9/55`. On a true regular tetrahedron it outputs
   `eta_reg_simplex(3) = 577351/1000000 ≥ 577/1000`.
4. **Negative mutation controls (must reject, bound `≥ 1`):**
   cut `t = 1/2` (bound ≈ `1.0081`); weakened `μ = 1/10` (≈ `1.0267`);
   axis scale `a = 1/2` in place of `59/25` (sound η `5/7`, bound ≈ `1.5293`).

Track B audit (`src/borsuk_4d_radius.py --audit`): the `1+4` and `4+1`
regular-tetrahedron allocations certify at `R² = 7/25` (`t = ±11/50`,
bounds ≈ `0.939`) and are rejected at `R² = 773/2500` (≈ `1.028`, `1.043`)
and at `R² = 2/5` — a single-cut `1+4` cover cannot certify `773/2500`
with the sound `η ≥ 1/√3`. (An earlier unsound pairwise-η version of this
script claimed `R² = 31/100`; that claim is withdrawn.) The Track B search
also explores 3-layer allocations and snapped spherical codes; a smoke
search (seed 1) certifies `R² = 29/100` for the `4+1` allocation, written
to `best.json`/`WIN_4d_5parts.json` in the output directory.

## Usage

```bash
# Build and audit (zero warnings required)
g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror -o borsuk_cert src/borsuk_cert.cpp
./borsuk_cert --audit                        # AUDIT PASS drift=0
python3 verifiers/verify_borsuk_py.py --audit
python3 src/borsuk_4d_radius.py --audit

# Search (example: 60 s for b(6) <= 30, 2 layers)
./borsuk_cert --mode search --dim 6 --target-parts 30 --layers 2 \
  --family code --seconds 60 --seed 7 --out results/b6-demo

# Dual-verify a certificate with the independent Python verifier
python3 verifiers/verify_borsuk_py.py --cert results/<job>/WIN_b6_parts30_code.json

# Track B (4D)
python3 src/borsuk_4d_radius.py --smoke --out results4d/smoke
python3 src/borsuk_4d_radius.py --seconds 3600 --seed 51 --out results4d/job51
```

Search families: `simplex-axis-half`, `code`, `axis-half`, `axis`, `half`,
`cube`, `roots`, `mixed`, `simplex`, `general`. Plans combine per-layer
generator types (true regular simplex (symbolic), positive axes, scaled
axes `±a e_i`, half-cube, full cube, `D_d` roots, unions, and snapped
spherical codes optimised by float repulsion) with rational cut(s) `t`
(2-layer) or `t₁<t₂` (3-layer), filling the exact target part count (code
layers take flexible counts). Outputs per run: `progress.json` (periodic),
`best_near_misses.json`, `SUMMARY.md`, and — only on exact certification
with every layer bound `< 1` — `WIN_b<n>_parts<M>_<family>.json` containing
the exact rational generators (or `"type": "regular_simplex"` layers),
per-generator witness axes, cuts, η values and bounds.

## CI: 20-way parallel sweep

`.github/workflows/borsuk-20way-sweep.yml` runs 20 parallel
`ubuntu-latest` jobs (`timeout-minutes: 250`, `fail-fast: false` under
`strategy`) on push to `main` and on `workflow_dispatch`: 4 jobs for
`b(5)≤11`, 5 for `b(6)≤30`, 5 for `b(7)≤44`, 4 for `b(8)≤85`, and 2 Track-B
4D jobs. Each job compiles with `-Wall -Wextra -Werror`, passes both audits,
runs a 3.5-hour checkpointed search (12600 s), dual-verifies any
`WIN_*.json` with the Python verifier, and uploads artefacts (30-day
retention).

## Files

- `src/borsuk_cert.cpp` — exact engine, audit, search.
- `src/borsuk_4d_radius.py` — Track B 4D radius explorer.
- `verifiers/verify_borsuk_py.py` — independent Python certifier/audit.
- `.github/workflows/borsuk-20way-sweep.yml` — 20-way CI sweep.
