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

**Cone bound η.** For a cone `C_i`, `η_i = −min{u·v : u,v ∈ C_i, |u|=|v|=1}`.
The engine enumerates the exact extreme rays of `C_i` by an exact-rational
double-description algorithm (start from a simplicial cone given by `d`
independent constraints, add the remaining constraints one at a time; a
pos/neg ray pair across a new hyperplane contributes a ray iff no third
ray's zero set strictly contains the pair's common zero set). Pairwise
ray inner products then bound every pair in the cone: if all ray-pair
dots are `≥ −η` (checked as `dot² ≤ η²|r|²|s|²` for negative dots), then
every unit pair in the cone also has dot `≥ −η`. Cones related by a signed
coordinate permutation that is *verified* to preserve `G` as a set share
one representative computation; non-pointed cones (constraint rows not
spanning) cannot be certified this way and cause the candidate to be
rejected by the C++ engine (in Track B, R³ cones from ≤3 generators contain
a line, hence have η = 1 exactly, and are handled as such).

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

1. **Tanaka `b(8) ≤ 86` parameters.** `R_8 = 2/3`, cut `t = 81/200`;
   upper cap: 8 simplex-frame cones `{e_i} ∪ {−(1,…,1)}` in `R⁷` with claimed
   `η_cap = 7/9` (computed ceiling `163637/1000000 ≤ 7/9`); lower layer:
   78 cones `{±(59/25)e_i} ∪ H_7` (`H_7` = product-`+1` half-cube vertices)
   with claimed `μ = 61/1000` (computed ceiling `60857/1000000 ≤ 61/1000`).
   Exact subdivision bounds: cap `< 1` and lower `≤ 599677/600000 < 1`
   (512 subdivisions; computed bound `0.999216…`). Scope note: the *claimed*
   η values above are sufficient bounds verified against our stated
   generator sets; they are not asserted to be Tanaka's internal values.
2. **Simplex-frame cap sanity for `n = 5,6,7,8`.** For the frame
   `{e_i} ∪ {−1}` in `R^{n−1}`, computed η ceilings are `≤ (n−1)/(n+1)`
   and the cap layer certifies `< 1` at `t = 7/20, 3/8, 2/5, 81/200`
   respectively. Also the one-piece whole-lens witness pair `(±R e_1, 0)`
   has squared distance `4R² > 1` for each `n`, so a single cone for the
   whole lens cannot suffice. (This is a sanity check on the implemented
   construction, not a reproduction of historical Lassak totals.)
3. **Negative mutation controls (must reject, bound `≥ 1`):**
   cut `t = 1/2` (bound ≈ `1.0081`); weakened `μ = 1/10` (≈ `1.0267`);
   axis scale `a = 1/2` in place of `59/25` (η ceiling `75593/200000`,
   bound ≈ `1.2408`).

Track B audit (`src/borsuk_4d_radius.py --audit`, η by exact brute-force
ray enumeration in `R³`): the `1+4` allocation (1 cap cone, 4 simplex-frame
lower cones, `t = 1/4`) and the `4+1` allocation (`t = −1/4`) both certify
at `R² = 773/2500` (bounds ≈ `0.9902` and `0.9972`) and are rejected at
`R² = 2/5`. A 12-second smoke search (seed 1) additionally certifies
`R² = 31/100` for the `1+4` allocation at `t = 1/4`; longer searches write
their best certified value to `best.json`/`SUMMARY.md` in the output dir.

## Usage

```bash
# Build and audit (zero warnings required)
g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror -o borsuk_cert src/borsuk_cert.cpp
./borsuk_cert --audit                        # AUDIT PASS drift=0
python3 verifiers/verify_borsuk_py.py --audit

# Search (example: 60 s for b(6) <= 30, 2 layers)
./borsuk_cert --mode search --dim 6 --target-parts 30 --layers 2 \
  --family code --seconds 60 --seed 7 --out results/b6-demo

# Dual-verify a certificate with the independent Python verifier
python3 verifiers/verify_borsuk_py.py --cert results/<job>/WIN_b6_parts30_code.json

# Track B (4D)
python3 src/borsuk_4d_radius.py --audit
python3 src/borsuk_4d_radius.py --smoke --out results4d/smoke
python3 src/borsuk_4d_radius.py --seconds 3600 --seed 51 --out results4d/job51
```

Search families: `simplex-axis-half`, `code`, `axis-half`, `axis`, `half`,
`cube`, `roots`, `mixed`, `simplex`, `general`. Plans combine per-layer
generator types (simplex frame, positive axes, scaled axes `±a e_i`,
half-cube, full cube, `D_d` roots, unions, and snapped spherical codes
optimised by float repulsion) with rational cut(s) `t` (2-layer) or
`t₁<t₂` (3-layer), filling the exact target part count (code layers take
flexible counts). Outputs per run: `progress.json` (periodic),
`best_near_misses.json`, `SUMMARY.md`, and — only on exact certification
with every layer bound `< 1` — `WIN_b<n>_parts<M>_<family>.json` containing
the exact rational generators, cuts, η values and bounds.

## CI: 20-way parallel sweep

`.github/workflows/borsuk-20way-sweep.yml` runs 20 parallel
`ubuntu-latest` jobs (`timeout-minutes: 250`, `fail-fast: false`) on push to
`main` and on `workflow_dispatch`: 4 jobs for `b(5)≤11`, 5 for `b(6)≤30`,
5 for `b(7)≤44`, 4 for `b(8)≤85`, and 2 Track-B 4D jobs. Each job compiles
with `-Wall -Wextra -Werror`, passes both audits, runs a 3.5-hour
checkpointed search (12600 s), dual-verifies any `WIN_*.json` with the
Python verifier, and uploads artefacts (30-day retention).

## Files

- `src/borsuk_cert.cpp` — exact engine, audit, search.
- `src/borsuk_4d_radius.py` — Track B 4D radius explorer.
- `verifiers/verify_borsuk_py.py` — independent Python certifier/audit.
- `.github/workflows/borsuk-20way-sweep.yml` — 20-way CI sweep.
