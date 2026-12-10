// Exact rational Borsuk cover discovery and certification engine.
//
// Author: Yassir Essai <yassirarchivist@proton.me> | MIT License
//
// Certification has two independent exact ingredients, both implemented here
// with __int128 rational arithmetic (no floating point is trusted):
//   1. Cone inner-product bounds.  For a finite generator set G in R^d the
//      Voronoi (normal) cones C_i = {u : u.g_i >= u.g_j for all j} cover R^d.
//      eta_i = -min{u.v : u,v in C_i, |u|=|v|=1} is certified from the exact
//      extreme rays of C_i, enumerated by an exact-rational double
//      description (DD) algorithm.  Cones related by an explicit signed
//      permutation of coordinates that preserves G as a set share the same
//      eta, so DD is run on orbit representatives only (the permutation is
//      verified against the whole set).
//   2. Lens layer bounds.  For the Jung lens
//      L_n = B(0,R) intersect B(R e_n, 1), R^2 = n/(2(n+1)), and a layer
//      z in [lo,hi] whose directions lie in one cone with u.v >= -eta, every
//      pair satisfies ||x-y||^2 <= rho(z)^2+rho(w)^2+(z-w)^2
//      + 2*max(0,eta)*rho(z)*rho(w), where rho(z)^2 is the minimum of the two
//      ball branches.  The right hand side is bounded above in exact rational
//      arithmetic by subdividing [lo,hi]; on each sub-rectangle the quadratic
//      part is bilinear after the z^2 terms cancel, hence its maximum over
//      the rectangle (and over R in a rational interval when R is irrational)
//      is attained at a corner and is evaluated exactly.  The square-root
//      term is bounded by rational ceiling square roots.  A subdivision bound
//      strictly below 1 therefore certifies squared diameter < 1.
//
// Floating point is used only to *find* candidates (screening); a cover is
// written out only after both ingredients above certify it exactly.

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

using i128 = __int128_t;
using u128 = __uint128_t;

// ---------------------------------------------------------------------------
// Checked __int128 helpers (overflow is an error, never silent wrap-around).
// ---------------------------------------------------------------------------
static i128 checkedAdd(i128 a, i128 b) {
    i128 r;
    if (__builtin_add_overflow(a, b, &r)) throw std::overflow_error("int128 addition overflow");
    return r;
}
static i128 checkedSub(i128 a, i128 b) {
    i128 r;
    if (__builtin_sub_overflow(a, b, &r)) throw std::overflow_error("int128 subtraction overflow");
    return r;
}
static i128 checkedMul(i128 a, i128 b) {
    i128 r;
    if (__builtin_mul_overflow(a, b, &r)) throw std::overflow_error("int128 multiplication overflow");
    return r;
}
static i128 checkedNeg(i128 a) {
    i128 r;
    if (__builtin_sub_overflow((i128)0, a, &r)) throw std::overflow_error("int128 negation overflow");
    return r;
}
static u128 absU128(i128 a) { return a < 0 ? (u128)(-(a + 1)) + 1 : (u128)a; }
static u128 gcdU128(u128 a, u128 b) {
    while (b != 0) { u128 t = a % b; a = b; b = t; }
    return a;
}
static std::string toString(i128 a) {
    if (a == 0) return "0";
    bool neg = a < 0;
    u128 u = absU128(a);
    std::string s;
    while (u > 0) { int digit = (int)(u % 10); s.push_back(char('0' + digit)); u /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}
static i128 floorSqrtU128(u128 x) {
    if (x == 0) return 0;
    long double approx = sqrtl((long double)x);
    u128 r = (u128)approx;
    if (r == 0) r = 1;
    auto sqLE = [&](u128 v) { return v <= x / v; };  // v*v <= x, overflow-free
    while (sqLE(r + 1)) ++r;
    while (!sqLE(r)) --r;
    return (i128)r;
}
static i128 ceilSqrtU128(u128 x) {
    i128 r = floorSqrtU128(x);
    if ((u128)r * (u128)r == x) return r;
    return r + 1;
}
static i128 ceilDivI128(i128 a, i128 b) {  // b > 0, a >= 0
    return (a + b - 1) / b;
}

// ---------------------------------------------------------------------------
// Rat: normalized exact rational with __int128 numerator/denominator.
// ---------------------------------------------------------------------------
struct Rat {
    i128 n = 0;  // numerator
    i128 d = 1;  // denominator > 0, gcd(|n|, d) = 1
    Rat() = default;
    Rat(long long v) : n(v), d(1) {}
    Rat(i128 num, i128 den) { *this = make(num, den); }
    static Rat make(i128 num, i128 den) {
        if (den == 0) throw std::invalid_argument("rational with zero denominator");
        if (den < 0) { num = checkedNeg(num); den = checkedNeg(den); }
        if (num == 0) return Rat();
        u128 g = gcdU128(absU128(num), (u128)den);
        Rat r;
        r.n = num / (i128)g;
        r.d = den / (i128)g;
        return r;
    }
    bool isZero() const { return n == 0; }
    int sign() const { return (n > 0) - (n < 0); }
    double toDouble() const { return (double)n / (double)d; }
    Rat abs() const { Rat r = *this; if (r.n < 0) r.n = checkedNeg(r.n); return r; }
    std::string numStr() const { return toString(n); }
    std::string denStr() const { return toString(d); }
    std::string str() const { return toString(n) + "/" + toString(d); }
    friend Rat operator+(const Rat& a, const Rat& b) {
        return Rat::make(checkedAdd(checkedMul(a.n, b.d), checkedMul(b.n, a.d)), checkedMul(a.d, b.d));
    }
    friend Rat operator-(const Rat& a, const Rat& b) {
        return Rat::make(checkedSub(checkedMul(a.n, b.d), checkedMul(b.n, a.d)), checkedMul(a.d, b.d));
    }
    friend Rat operator*(const Rat& a, const Rat& b) {
        return Rat::make(checkedMul(a.n, b.n), checkedMul(a.d, b.d));
    }
    friend Rat operator/(const Rat& a, const Rat& b) {
        if (b.n == 0) throw std::invalid_argument("rational division by zero");
        return Rat::make(checkedMul(a.n, b.d), checkedMul(a.d, b.n));
    }
    Rat operator-() const { Rat r = *this; r.n = checkedNeg(r.n); return r; }
    Rat& operator+=(const Rat& b) { *this = *this + b; return *this; }
    Rat& operator-=(const Rat& b) { *this = *this - b; return *this; }
    Rat& operator*=(const Rat& b) { *this = *this * b; return *this; }
    // Exact comparison by the Euclidean (continued-fraction) algorithm, so
    // no cross-product of large numerators/denominators is ever formed.
    int compare(const Rat& b) const {
        i128 an = n, ad = d, bn = b.n, bd = b.d;
        int flip = 1;
        while (true) {
            i128 qa = an >= 0 ? an / ad : -((-an + ad - 1) / ad);
            i128 qb = bn >= 0 ? bn / bd : -((-bn + bd - 1) / bd);
            if (qa != qb) return flip * (qa < qb ? -1 : 1);
            i128 ra = checkedSub(an, checkedMul(qa, ad));
            i128 rb = checkedSub(bn, checkedMul(qb, bd));
            if (ra == 0 && rb == 0) return 0;
            if (ra == 0) return -flip;
            if (rb == 0) return flip;
            i128 tn = ad, td = ra;
            an = tn; ad = td;
            tn = bd; td = rb;
            bn = tn; bd = td;
            flip = -flip;
        }
    }
    friend bool operator==(const Rat& a, const Rat& b) { return a.n == b.n && a.d == b.d; }
    friend bool operator!=(const Rat& a, const Rat& b) { return !(a == b); }
    friend bool operator<(const Rat& a, const Rat& b) { return a.compare(b) < 0; }
    friend bool operator>(const Rat& a, const Rat& b) { return b < a; }
    friend bool operator<=(const Rat& a, const Rat& b) { return !(b < a); }
    friend bool operator>=(const Rat& a, const Rat& b) { return !(a < b); }
};
static Rat ratAbs(const Rat& a) { return a.abs(); }
static Rat ratMin(const Rat& a, const Rat& b) { return a < b ? a : b; }
static Rat ratMax(const Rat& a, const Rat& b) { return a < b ? b : a; }
// Smallest multiple of 1/scale that is >= sqrt(x), for x >= 0.
static Rat sqrtCeilRat(const Rat& x, long long scale) {
    if (x.sign() < 0) throw std::invalid_argument("sqrt of negative rational");
    if (x.isZero()) return Rat(0);
    i128 sc = scale;
    i128 need = ceilDivI128(checkedMul(x.n, checkedMul(sc, sc)), x.d);
    i128 k = ceilSqrtU128((u128)need);
    return Rat::make(k, sc);
}

using Vec = std::vector<Rat>;
static Rat dotRat(const Vec& a, const Vec& b) {
    Rat s(0);
    for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
    return s;
}
static double dotDouble(const std::vector<double>& a, const std::vector<double>& b) {
    double s = 0;
    for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
    return s;
}
// Scale a rational vector by a positive factor to a primitive integer vector.
static Vec primitiveVec(const Vec& v) {
    i128 l = 1;
    for (const auto& x : v) {
        i128 g = (i128)gcdU128((u128)l, (u128)x.d);
        l = checkedMul(l / g, x.d);
    }
    std::vector<i128> ints(v.size());
    u128 gg = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        ints[i] = checkedMul(v[i].n, l / v[i].d);
        gg = gcdU128(gg, absU128(ints[i]));
    }
    Vec out(v.size());
    for (size_t i = 0; i < v.size(); ++i) {
        i128 val = ints[i];
        if (gg > 1) val /= (i128)gg;
        out[i] = Rat(val);
    }
    return out;
}

// Solve B x = rhs exactly (B square, nonsingular).  Returns nullopt if singular.
static std::optional<Vec> solveLin(const std::vector<Vec>& B, const Vec& rhs) {
    int d = (int)rhs.size();
    std::vector<Vec> A = B;
    for (int i = 0; i < d; ++i) A[i].push_back(rhs[i]);
    for (int c = 0; c < d; ++c) {
        int piv = -1;
        for (int r = c; r < d; ++r) if (!A[r][c].isZero()) { piv = r; break; }
        if (piv < 0) return std::nullopt;
        std::swap(A[c], A[piv]);
        Rat pv = A[c][c];
        for (int k = c; k <= d; ++k) A[c][k] = A[c][k] / pv;
        for (int r = 0; r < d; ++r) {
            if (r != c && !A[r][c].isZero()) {
                Rat f = A[r][c];
                for (int k = c; k <= d; ++k) A[r][k] = A[r][k] - f * A[c][k];
            }
        }
    }
    Vec x(d);
    for (int i = 0; i < d; ++i) x[i] = A[i][d];
    return x;
}
// Indices of the first `want` linearly independent rows (exact reduced basis).
static std::vector<int> independentFirstRows(const std::vector<Vec>& rows, int want) {
    // basis rows kept in reduced form: basis[k] has pivot piv[k] == 1 and
    // zero in the pivot column of every other basis row.
    std::vector<Vec> basis;
    std::vector<int> pivOf;
    std::vector<int> sel;
    int d = rows.empty() ? 0 : (int)rows[0].size();
    for (int idx = 0; idx < (int)rows.size() && (int)sel.size() < want; ++idx) {
        Vec v = rows[idx];
        for (size_t k = 0; k < basis.size(); ++k) {
            int p = pivOf[k];
            if (!v[p].isZero()) {
                Rat f = v[p];
                for (int c = 0; c < d; ++c) v[c] -= f * basis[k][c];
            }
        }
        int p = -1;
        for (int c = 0; c < d; ++c) if (!v[c].isZero()) { p = c; break; }
        if (p < 0) continue;
        Rat pv = v[p];
        for (int c = 0; c < d; ++c) v[c] = v[c] / pv;
        for (size_t k = 0; k < basis.size(); ++k) {
            int q = pivOf[k];
            if (!basis[k][p].isZero()) {
                Rat f = basis[k][p];
                for (int c = 0; c < d; ++c) basis[k][c] -= f * v[c];
            }
            (void)q;
        }
        basis.push_back(v);
        pivOf.push_back(p);
        sel.push_back(idx);
        if ((int)sel.size() >= want) break;
    }
    return sel;
}

// Exact double description: extreme rays of {u : A_j . u >= 0 for all j},
// where A_j = g_i - g_j.  The cone is started from the simplicial cone given
// by d independent constraints and the remaining constraints are added one
// by one; a pair of rays across a new hyperplane contributes a new ray iff
// the pair is adjacent in the current cone, tested with the standard
// zero-set criterion (no third ray's zero set strictly contains the pair's
// common zero set).  Rays are kept as primitive integer vectors.
static std::vector<Vec> extremeRays(const std::vector<Vec>& gens, int i,
                                  const std::chrono::steady_clock::time_point* deadline = nullptr) {
    int d = (int)gens[i].size();
    int M = (int)gens.size();
    if ((int)gens.size() - 1 >= 127) throw std::invalid_argument("too many generators for exact cone enumeration (max 127)");
    std::vector<int> others;
    for (int j = 0; j < M; ++j) if (j != i) others.push_back(j);
    auto subRow = [&](int j) {
        Vec a(d);
        for (int k = 0; k < d; ++k) a[k] = gens[i][k] - gens[j][k];
        return a;
    };
    // Order constraints by normalised generator dot (floating point is used
    // only as an ordering heuristic; the result is independent of it).
    std::vector<double> giD(d);
    for (int k = 0; k < d; ++k) giD[k] = gens[i][k].toDouble();
    double ni = std::sqrt(dotDouble(giD, giD));
    std::sort(others.begin(), others.end(), [&](int a, int b) {
        std::vector<double> ga(d), gb(d);
        for (int k = 0; k < d; ++k) { ga[k] = gens[a][k].toDouble(); gb[k] = gens[b][k].toDouble(); }
        double da = dotDouble(giD, ga) / (ni * std::sqrt(dotDouble(ga, ga)) + 1e-300);
        double db = dotDouble(giD, gb) / (ni * std::sqrt(dotDouble(gb, gb)) + 1e-300);
        if (da != db) return da > db;
        return a < b;
    });
    std::vector<Vec> rows;
    rows.reserve(others.size());
    for (int j : others) rows.push_back(subRow(j));
    std::vector<int> selLocal = independentFirstRows(rows, d);
    if ((int)selLocal.size() < d) {
        // The cone is not pointed (constraint normals do not span): it has no
        // finite extreme-ray description usable here.  Treat as empty for
        // eta purposes is unsound, so signal failure via an exception that
        // callers convert to "cannot certify".
        throw std::runtime_error("normal cone is not pointed (constraints do not span)");
    }
    std::vector<int> procIdx;  // indices into rows, selected first
    std::vector<char> isSel(rows.size(), 0);
    for (int t : selLocal) { procIdx.push_back(t); isSel[t] = 1; }
    for (size_t t = 0; t < rows.size(); ++t) if (!isSel[t]) procIdx.push_back((int)t);
    std::vector<Vec> B;
    for (int t : selLocal) B.push_back(rows[t]);
    std::vector<Vec> rays;
    std::vector<u128> masks;
    u128 full = (d >= 128) ? ~(u128)0 : (((u128)1 << d) - 1);
    for (int k = 0; k < d; ++k) {
        Vec e(d, Rat(0));
        e[k] = Rat(1);
        auto r = solveLin(B, e);
        if (!r) throw std::runtime_error("singular initial cone basis");
        rays.push_back(primitiveVec(*r));
        masks.push_back(full ^ ((u128)1 << k));
    }
    for (int step = d; step < (int)procIdx.size(); ++step) {
        if (deadline && (step & 3) == 0 && std::chrono::steady_clock::now() > *deadline)
            throw std::runtime_error("exact attempt deadline exceeded");
        const Vec& a = rows[procIdx[step]];
        u128 bit = (u128)1 << step;
        size_t R = rays.size();
        std::vector<Rat> vals(R);
        std::vector<int> pos, neg, zero;
        for (size_t t = 0; t < R; ++t) {
            vals[t] = dotRat(a, rays[t]);
            if (vals[t].sign() > 0) pos.push_back((int)t);
            else if (vals[t].sign() < 0) neg.push_back((int)t);
            else zero.push_back((int)t);
        }
        std::vector<Vec> newRays;
        std::vector<u128> newMasks;
        auto keepIdx = pos;
        keepIdx.insert(keepIdx.end(), zero.begin(), zero.end());
        for (int t : keepIdx) {
            newRays.push_back(rays[t]);
            newMasks.push_back(masks[t] | (vals[t].sign() == 0 ? bit : (u128)0));
        }
        for (int pi : pos) {
            for (int ni2 : neg) {
                u128 inter = masks[pi] & masks[ni2];
                bool adj = true;
                for (size_t m = 0; m < R; ++m) {
                    if ((int)m == pi || (int)m == ni2) continue;
                    if ( (inter & ~masks[m]) == 0 && masks[m] != inter ) { adj = false; break; }
                }
                if (!adj) continue;
                Vec rn(d);
                for (int k = 0; k < d; ++k) rn[k] = vals[pi] * rays[ni2][k] - vals[ni2] * rays[pi][k];
                rn = primitiveVec(rn);
                bool dup = false;
                for (const auto& q : newRays) if (q == rn) { dup = true; break; }
                if (!dup) { newRays.push_back(rn); newMasks.push_back(inter | bit); }
            }
        }
        rays = std::move(newRays);
        masks = std::move(newMasks);
        if (rays.empty()) break;
    }
    return rays;
}

// ---------------------------------------------------------------------------
// Signed-permutation orbits of the generator set.
// ---------------------------------------------------------------------------
struct SignedPerm {
    std::vector<int> perm;   // result[k] = sign[k] * gen[perm[k]]
    std::vector<int> sign;   // +1 / -1
};
static Vec applyPerm(const Vec& g, const SignedPerm& sp) {
    Vec out(g.size());
    for (size_t k = 0; k < g.size(); ++k) out[k] = sp.sign[k] > 0 ? g[sp.perm[k]] : -g[sp.perm[k]];
    return out;
}
static std::optional<SignedPerm> findTransform(const std::vector<Vec>& gens, int rep, int target,
                                               const std::chrono::steady_clock::time_point* deadline = nullptr) {
    int d = (int)gens[rep].size();
    std::vector<Rat> absRep(d), absTar(d);
    for (int k = 0; k < d; ++k) { absRep[k] = ratAbs(gens[rep][k]); absTar[k] = ratAbs(gens[target][k]); }
    std::vector<Rat> sRep = absRep, sTar = absTar;
    std::sort(sRep.begin(), sRep.end());
    std::sort(sTar.begin(), sTar.end());
    if (sRep != sTar) return std::nullopt;
    std::set<Vec> genSet(gens.begin(), gens.end());
    SignedPerm sp;
    sp.perm.assign(d, -1);
    sp.sign.assign(d, 1);
    std::vector<char> used(d, 0);
    int tried = 0;
    const int kMaxTried = 20000;
    std::optional<SignedPerm> found;
    std::function<void(int)> dfs = [&](int k) {
        if (found) return;
        if (k == d) {
            if (++tried > kMaxTried) return;
            if (deadline && (tried & 63) == 0 && std::chrono::steady_clock::now() > *deadline)
                throw std::runtime_error("exact attempt deadline exceeded");
            for (const auto& g : gens) {
                if (genSet.find(applyPerm(g, sp)) == genSet.end()) return;
            }
            found = sp;
            return;
        }
        for (int p = 0; p < d; ++p) {
            if (used[p]) continue;
            if (absRep[p] != absTar[k]) continue;
            used[p] = 1;
            sp.perm[k] = p;
            sp.sign[k] = gens[target][k] == gens[rep][p] ? 1 : -1;
            if (gens[rep][p].isZero()) sp.sign[k] = 1;
            dfs(k + 1);
            used[p] = 0;
            if (found) return;
        }
    };
    dfs(0);
    return found;
}
struct OrbitInfo {
    std::vector<int> reps;
    std::vector<int> repOf;
};
static OrbitInfo computeOrbits(const std::vector<Vec>& gens,
                               const std::chrono::steady_clock::time_point* deadline = nullptr) {
    OrbitInfo oi;
    oi.repOf.assign(gens.size(), -1);
    for (size_t i = 0; i < gens.size(); ++i) {
        bool placed = false;
        for (int r : oi.reps) {
            if (deadline && std::chrono::steady_clock::now() > *deadline)
                throw std::runtime_error("exact attempt deadline exceeded");
            if (findTransform(gens, r, (int)i, deadline)) { oi.repOf[i] = r; placed = true; break; }
        }
        if (!placed) { oi.reps.push_back((int)i); oi.repOf[i] = (int)i; }
    }
    return oi;
}

// Exact check that eta_claim bounds every ray pair of every representative
// cone: for dot < 0 need dot^2 <= eta_claim^2 |r|^2 |s|^2.
static bool etaClaimValidForRays(const std::vector<Vec>& rays, const Rat& etaClaim) {
    Rat etaSq = etaClaim * etaClaim;
    for (size_t i = 0; i < rays.size(); ++i) {
        Rat ni = dotRat(rays[i], rays[i]);
        for (size_t j = i + 1; j < rays.size(); ++j) {
            Rat dt = dotRat(rays[i], rays[j]);
            if (dt.sign() >= 0) continue;
            Rat ns = dotRat(rays[j], rays[j]);
            if (dt * dt > etaSq * ni * ns) return false;
        }
    }
    return true;
}
// Rational ceiling (on a 1/scale grid) of the true eta of one cone.
static Rat etaCeilForRays(const std::vector<Vec>& rays, long long scale) {
    Rat best(0);
    for (size_t i = 0; i < rays.size(); ++i) {
        Rat ni = dotRat(rays[i], rays[i]);
        for (size_t j = i + 1; j < rays.size(); ++j) {
            Rat dt = dotRat(rays[i], rays[j]);
            if (dt.sign() >= 0) continue;
            Rat ns = dotRat(rays[j], rays[j]);
            Rat val = (dt * dt) / (ni * ns);
            Rat cand = sqrtCeilRat(val, scale);
            if (cand > best) best = cand;
        }
    }
    return best;
}
struct EtaResult {
    bool ok = false;          // DD succeeded for every representative
    Rat etaCeil;              // >= 0, ceiling of true eta over all cones
    int conesComputed = 0;    // representative cones run through DD
    long long rayPairs = 0;
    std::string error;
};
// Eta over all cones of a generator set, via orbit representatives.
static EtaResult etaForGenerators(const std::vector<Vec>& gens, long long scale = 1000000,
                                  const std::chrono::steady_clock::time_point* deadline = nullptr) {
    EtaResult res;
    try {
        OrbitInfo oi = computeOrbits(gens, deadline);
        Rat best(0);
        for (int r : oi.reps) {
            if (deadline && std::chrono::steady_clock::now() > *deadline)
                throw std::runtime_error("exact attempt deadline exceeded");
            auto rays = extremeRays(gens, r, deadline);
            res.rayPairs += (long long)rays.size() * (long long)rays.size();
            Rat e = etaCeilForRays(rays, scale);
            if (e > best) best = e;
            ++res.conesComputed;
        }
        res.etaCeil = best;
        res.ok = true;
    } catch (const std::exception& ex) {
        res.error = ex.what();
    }
    return res;
}
// Verify a claimed eta against every representative cone.
static bool etaClaimValid(const std::vector<Vec>& gens, const Rat& etaClaim, int* conesOut = nullptr,
                          const std::chrono::steady_clock::time_point* deadline = nullptr) {
    try {
        OrbitInfo oi = computeOrbits(gens, deadline);
        int c = 0;
        for (int r : oi.reps) {
            auto rays = extremeRays(gens, r, deadline);
            if (!etaClaimValidForRays(rays, etaClaim)) return false;
            ++c;
        }
        if (conesOut) *conesOut = c;
        return true;
    } catch (...) {
        return false;
    }
}

// ---------------------------------------------------------------------------
// Jung lens parameters and the exact layer-bound subdivision.
// ---------------------------------------------------------------------------
struct Lens {
    int n = 0;
    Rat R2;
    Rat Rlo, Rup;      // rational bounds Rlo^2 <= R2 <= Rup^2, denominator 10^6
    double dn = 0;     // float dim helpers (screening only)
    double Rf = 0;
    double R2f = 0;
};
static Lens makeLens(int n) {
    Lens L;
    L.n = n;
    L.R2 = Rat(n, 2 * (n + 1));
    const long long SCALE = 1000000;
    i128 sc = SCALE;
    i128 need = (checkedMul(L.R2.n, checkedMul(sc, sc))) / L.R2.d;  // floor
    i128 k = floorSqrtU128((u128)need);
    L.Rlo = Rat::make(k, sc);
    if (L.Rlo * L.Rlo == L.R2) L.Rup = L.Rlo;
    else L.Rup = Rat::make(k + 1, sc);
    L.R2f = L.R2.toDouble();
    L.Rf = std::sqrt(L.R2f);
    return L;
}
// Sup over a rectangle [li,ri]x[lj,rj] of one branch combination
//   branchP(z) + branchQ(w) + (z-w)^2
// where branch1(z) = R^2 - z^2 and branch2(z) = 1 - R^2 + 2Rz - z^2.
// The z^2/w^2 terms cancel, leaving a bilinear expression whose maximum over
// the rectangle is at a corner; the dependence on R is maximised over
// [Rlo,Rup] in exact rational arithmetic (concave quadratic, endpoint or
// vertex).  p,q in {1,2}.
static Rat supBranchCombo(int p, int q, const Rat& li, const Rat& ri,
                          const Rat& lj, const Rat& rj, const Lens& L) {
    Rat best;
    bool first = true;
    const Rat zs[2] = {li, ri};
    const Rat ws[2] = {lj, rj};
    for (const Rat& z : zs) {
        for (const Rat& w : ws) {
            Rat v;
            if (p == 1 && q == 1) {
                v = Rat(2) * L.R2 - Rat(2) * z * w;
            } else if (p == 2 && q == 1) {
                const Rat& Rr = (z.sign() >= 0) ? L.Rup : L.Rlo;
                v = Rat(1) + Rat(2) * Rr * z - Rat(2) * z * w;
            } else if (p == 1 && q == 2) {
                const Rat& Rr = (w.sign() >= 0) ? L.Rup : L.Rlo;
                v = Rat(1) + Rat(2) * Rr * w - Rat(2) * z * w;
            } else {
                Rat mid = (z + w) / Rat(2);
                Rat Rr = ratMin(ratMax(mid, L.Rlo), L.Rup);
                v = Rat(2) - Rat(2) * Rr * Rr + Rat(2) * Rr * (z + w) - Rat(2) * z * w;
            }
            if (first || v > best) { best = v; first = false; }
        }
    }
    return best;
}
// Branch region of a subinterval: {2} if branch2 <= branch1 throughout
// (all z in interval, all R in [Rlo,Rup]), {1} if branch1 <= branch2
// throughout, else {1,2}.  branch2-branch1 = 1 - 2R^2 + 2Rz.
static std::vector<int> branchRegion(const Rat& l, const Rat& r, const Lens& L) {
    // max of h(R,z)=1-2R^2+2Rz over z<=r, R in interval: linear in z with
    // positive coefficient -> z=r; concave in R -> vertex clamp(r/2).
    Rat rStar = ratMin(ratMax(r / Rat(2), L.Rlo), L.Rup);
    Rat hmax = Rat(1) - Rat(2) * rStar * rStar + Rat(2) * rStar * r;
    if (hmax <= Rat(0)) return {2};
    // min over z>=l (z=l), endpoints in R (concave).
    Rat h1 = Rat(1) - Rat(2) * L.Rlo * L.Rlo + Rat(2) * L.Rlo * l;
    Rat h2 = Rat(1) - Rat(2) * L.Rup * L.Rup + Rat(2) * L.Rup * l;
    if (ratMin(h1, h2) >= Rat(0)) return {1};
    return {1, 2};
}
struct LayerBoundResult {
    Rat bound;
    int subdiv = 0;
    int intervals = 0;
};
// Exact upper bound for squared diameter in one horizontal layer [lo,hi]
// with cone bound u.v >= -eta, by rational subdivision (see header).
static LayerBoundResult layerBoundExact(const Lens& L, const Rat& lo, const Rat& hi,
                                        const Rat& eta, int subdiv) {
    if (!(lo < hi)) throw std::invalid_argument("empty layer interval");
    std::set<Rat> ptSet;
    for (int i = 0; i <= subdiv; ++i) {
        Rat p = lo + (hi - lo) * Rat(i) / Rat(subdiv);
        ptSet.insert(p);
    }
    if (lo < Rat(0) && Rat(0) < hi) ptSet.insert(Rat(0));
    // Bracket the branch crossover zc = R - 1/(2R) by rationals on a 10^6
    // grid (float only *suggests* the points; every point used is rational
    // and the region test above is exact, so soundness does not depend on
    // the float value).
    double zcf = L.Rf - 1.0 / (2.0 * L.Rf);
    auto addBracket = [&](double v) {
        long long k = (long long)std::floor(v * 1000000.0);
        for (long long kk = k - 1; kk <= k + 2; ++kk) {
            Rat p = Rat::make((i128)kk, (i128)1000000);
            if (lo < p && p < hi) ptSet.insert(p);
        }
    };
    addBracket(zcf);
    std::vector<Rat> pts(ptSet.begin(), ptSet.end());
    int N = (int)pts.size() - 1;
    std::vector<Rat> A(N), sA(N);
    std::vector<std::vector<int>> region(N);
    const long long SQSCALE = 1000000;
    for (int i = 0; i < N; ++i) {
        Rat l = pts[i], r = pts[i + 1];
        Rat minz2;
        if (l <= Rat(0) && Rat(0) <= r) minz2 = Rat(0);
        else minz2 = ratMin(l * l, r * r);
        Rat b1 = L.R2 - minz2;
        Rat dist;
        if (r < L.Rlo) dist = L.Rlo - r;
        else if (L.Rup < l) dist = l - L.Rup;
        else dist = Rat(0);
        Rat b2 = Rat(1) - dist * dist;
        Rat ai = ratMin(b1, b2);
        if (ai.sign() < 0) ai = Rat(0);
        A[i] = ai;
        sA[i] = ai.isZero() ? Rat(0) : sqrtCeilRat(ai, SQSCALE);
        region[i] = branchRegion(l, r, L);
    }
    Rat best;
    bool first = true;
    Rat etaPos = eta.sign() > 0 ? eta : Rat(0);
    for (int i = 0; i < N; ++i) {
        for (int j = i; j < N; ++j) {
            Rat supB;
            bool firstB = true;
            for (int p : region[i]) {
                for (int q : region[j]) {
                    Rat v = supBranchCombo(p, q, pts[i], pts[i + 1], pts[j], pts[j + 1], L);
                    if (firstB || v < supB) { supB = v; firstB = false; }
                }
            }
            Rat cross = etaPos.isZero() ? Rat(0) : Rat(2) * etaPos * sA[i] * sA[j];
            Rat U = supB + cross;
            if (first || U > best) { best = U; first = false; }
        }
    }
    LayerBoundResult res;
    res.bound = best;
    res.subdiv = subdiv;
    res.intervals = N;
    return res;
}
// Try increasing subdivisions until the bound certifies (< 1); return the
// smallest bound found.
static LayerBoundResult layerBoundAdaptive(const Lens& L, const Rat& lo, const Rat& hi,
                                           const Rat& eta, int maxSubdiv = 1024) {
    LayerBoundResult best;
    bool have = false;
    for (int s : {64, 128, 256, 512, 1024}) {
        if (s > maxSubdiv) break;
        LayerBoundResult r = layerBoundExact(L, lo, hi, eta, s);
        if (!have || r.bound < best.bound) { best = r; have = true; }
        if (best.bound < Rat(1)) break;
    }
    return best;
}

// ---------------------------------------------------------------------------
// Generator families (exact rational coordinates in R^d).
// ---------------------------------------------------------------------------
static std::vector<Vec> simplexFrame(int d) {
    std::vector<Vec> g;
    for (int i = 0; i < d; ++i) { Vec v(d, Rat(0)); v[i] = Rat(1); g.push_back(v); }
    g.push_back(Vec(d, Rat(-1)));
    return g;
}
static std::vector<Vec> positiveAxes(int d) {
    std::vector<Vec> g;
    for (int i = 0; i < d; ++i) { Vec v(d, Rat(0)); v[i] = Rat(1); g.push_back(v); }
    return g;
}
static std::vector<Vec> axisGens(int d, const Rat& a) {
    std::vector<Vec> g;
    for (int i = 0; i < d; ++i) {
        Vec vp(d, Rat(0)), vm(d, Rat(0));
        vp[i] = a; vm[i] = -a;
        g.push_back(vp); g.push_back(vm);
    }
    return g;
}
static std::vector<Vec> halfCubeGens(int d) {
    std::vector<Vec> g;
    int total = 1 << d;
    for (int mask = 0; mask < total; ++mask) {
        Vec v(d);
        int neg = 0;
        for (int k = 0; k < d; ++k) {
            int bit = (mask >> k) & 1;  // 1 encodes -1
            v[k] = Rat(bit ? -1 : 1);
            if (bit) ++neg;
        }
        if (neg % 2 == 0) g.push_back(v);
    }
    return g;
}
static std::vector<Vec> fullCubeGens(int d) {
    std::vector<Vec> g;
    int total = 1 << d;
    for (int mask = 0; mask < total; ++mask) {
        Vec v(d);
        for (int k = 0; k < d; ++k) v[k] = Rat(((mask >> k) & 1) ? -1 : 1);
        g.push_back(v);
    }
    return g;
}
static std::vector<Vec> rootsDGens(int d) {
    std::vector<Vec> g;
    for (int i = 0; i < d; ++i) {
        for (int j = i + 1; j < d; ++j) {
            for (int si : {1, -1}) for (int sj : {1, -1}) {
                Vec v(d, Rat(0));
                v[i] = Rat(si); v[j] = Rat(sj);
                g.push_back(v);
            }
        }
    }
    return g;
}
static std::vector<Vec> unionGens(std::vector<std::vector<Vec>> parts) {
    std::vector<Vec> out;
    std::set<Vec> seen;
    for (auto& part : parts) {
        for (auto& v : part) if (seen.insert(v).second) out.push_back(v);
    }
    return out;
}
static std::vector<Vec> axisHalfGens(int d, const Rat& a) {
    return unionGens({axisGens(d, a), halfCubeGens(d)});
}
// Spherical-code generators snapped to denominator Q (float optimisation is
// used only to propose points; the snapped rationals are the generators).
static std::vector<Vec> codeGens(int d, int M, uint64_t seed, int Q) {
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> gauss(0.0, 1.0);
    std::vector<std::vector<double>> pts(M, std::vector<double>(d));
    for (int i = 0; i < M; ++i) {
        double n2 = 0;
        for (int k = 0; k < d; ++k) { pts[i][k] = gauss(rng); n2 += pts[i][k] * pts[i][k]; }
        if (n2 == 0) { pts[i][0] = 1; n2 = 1; }
        double inv = 1.0 / std::sqrt(n2);
        for (int k = 0; k < d; ++k) pts[i][k] *= inv;
    }
    const int steps = M <= 24 ? 400 : (M <= 48 ? 250 : 160);
    for (int step = 0; step < steps; ++step) {
        double lr = 0.25 * (1.0 - (double)step / steps) + 0.01;
        std::vector<std::vector<double>> force(M, std::vector<double>(d, 0.0));
        for (int i = 0; i < M; ++i) {
            for (int j = 0; j < M; ++j) {
                if (i == j) continue;
                double dt = dotDouble(pts[i], pts[j]);
                double denom = std::max(0.05, 1.0 - dt);
                double w = 1.0 / (denom * denom);
                for (int k = 0; k < d; ++k) force[i][k] += w * (pts[i][k] - pts[j][k]);
            }
        }
        for (int i = 0; i < M; ++i) {
            // tangential gradient step on the sphere (maximise min distance)
            double radial = 0;
            for (int k = 0; k < d; ++k) radial += force[i][k] * pts[i][k];
            double n2 = 0;
            for (int k = 0; k < d; ++k) {
                pts[i][k] += lr * 0.02 * (force[i][k] - radial * pts[i][k]);
                n2 += pts[i][k] * pts[i][k];
            }
            double inv = 1.0 / std::sqrt(n2);
            for (int k = 0; k < d; ++k) pts[i][k] *= inv;
        }
    }
    std::vector<Vec> out;
    std::set<Vec> seen;
    for (int i = 0; i < M; ++i) {
        Vec v(d);
        for (int k = 0; k < d; ++k) {
            long long q = llround(pts[i][k] * (double)Q);
            v[k] = Rat::make((i128)q, (i128)Q);
        }
        bool zero = true;
        for (auto& x : v) if (!x.isZero()) zero = false;
        if (zero) { v[0] = Rat(1); zero = false; }
        if (!seen.insert(v).second) {
            // nudge first coordinate by one grid step (still exact rational)
            v[0] += Rat::make((i128)1, (i128)Q);
            seen.insert(v);
        }
        out.push_back(v);
    }
    return out;
}
static std::vector<std::vector<double>> toDoubleGens(const std::vector<Vec>& gens) {
    std::vector<std::vector<double>> out;
    for (auto& g : gens) {
        std::vector<double> v(g.size());
        for (size_t k = 0; k < g.size(); ++k) v[k] = g[k].toDouble();
        out.push_back(v);
    }
    return out;
}
static std::string gensKey(const std::vector<Vec>& gens) {
    std::string s;
    for (auto& g : gens) {
        s += "[";
        for (auto& x : g) { s += x.numStr(); s += "/"; s += x.denStr(); s += ","; }
        s += "];";
    }
    return s;
}

// ---------------------------------------------------------------------------
// Exact certification of a layered cover candidate.
// ---------------------------------------------------------------------------
struct LayerInput {
    std::string role;  // "cap" | "mid" | "low"
    std::vector<Vec> gens;
    Rat lo, hi;
    std::optional<Rat> etaClaim;  // if set, verified and used for the bound
    bool etaAlreadyVerified = false;  // etaClaim just computed from these gens by DD
};
struct LayerCert {
    std::string role;
    int cones = 0;
    Rat etaUsed;
    Rat bound;
    int subdiv = 0;
    bool ok = false;
    std::string error;
};
static bool certifyLayers(const Lens& lens, const std::vector<LayerInput>& layers,
                          std::vector<LayerCert>& out, int maxSubdiv = 1024,
                          const std::chrono::steady_clock::time_point* deadline = nullptr) {
    out.clear();
    bool all = true;
    for (const auto& li : layers) {
        LayerCert c;
        c.role = li.role;
        c.cones = (int)li.gens.size();
        try {
            Rat etaUsed;
            if (li.etaClaim) {
                if (!li.etaAlreadyVerified && !etaClaimValid(li.gens, *li.etaClaim, nullptr, deadline)) {
                    c.error = "claimed eta is below the true cone eta";
                    c.ok = false; out.push_back(c); all = false; continue;
                }
                etaUsed = *li.etaClaim;
            } else {
                EtaResult er = etaForGenerators(li.gens, 1000000, deadline);
                if (!er.ok) {
                    c.error = er.error;
                    c.ok = false; out.push_back(c); all = false; continue;
                }
                etaUsed = er.etaCeil;
            }
            c.etaUsed = etaUsed;
            LayerBoundResult br = layerBoundAdaptive(lens, li.lo, li.hi, etaUsed, maxSubdiv);
            c.bound = br.bound;
            c.subdiv = br.subdiv;
            c.ok = br.bound < Rat(1);
            if (!c.ok) all = false;
        } catch (const std::exception& ex) {
            c.error = ex.what();
            c.ok = false;
            all = false;
        }
        out.push_back(c);
    }
    return all;
}

// ---------------------------------------------------------------------------
// Audit (calibration gates).  drift=0 means every exact gate below holds.
// ---------------------------------------------------------------------------
static std::string fmtRat(const Rat& r) {
    char buf[128];
    std::snprintf(buf, sizeof(buf), "%.10g", r.toDouble());
    return r.numStr() + "/" + r.denStr() + " (~" + buf + ")";
}
static bool runAudit() {
    bool ok = true;
    auto check = [&](const std::string& name, bool cond, const std::string& detail) {
        std::cout << (cond ? "[PASS] " : "[FAIL] ") << name;
        if (!detail.empty()) std::cout << " " << detail;
        std::cout << "\n";
        if (!cond) ok = false;
    };
    std::cout << "== Borsuk exact rational audit ==\n";
    // (a) Tanaka b(8) <= 86 calibration.
    {
        Lens L8 = makeLens(8);
        Rat t = Rat::make(81, 200);
        Rat etaCapClaim = Rat::make(7, 9);
        Rat etaLowClaim = Rat::make(61, 1000);
        auto capGens = simplexFrame(7);
        auto lowGens = axisHalfGens(7, Rat::make(59, 25));
        check("tanaka.parts", (int)capGens.size() + (int)lowGens.size() == 86,
              "cap cones=" + std::to_string(capGens.size()) + " low cones=" + std::to_string(lowGens.size()));
        EtaResult capEta = etaForGenerators(capGens);
        check("tanaka.cap_eta", capEta.ok && capEta.etaCeil <= etaCapClaim,
              "eta_cap(ceil)=" + fmtRat(capEta.etaCeil) + " <= 7/9" + (capEta.ok ? "" : " error=" + capEta.error));
        EtaResult lowEta = etaForGenerators(lowGens);
        check("tanaka.low_eta", lowEta.ok && lowEta.etaCeil <= etaLowClaim,
              "mu(ceil)=" + fmtRat(lowEta.etaCeil) + " <= 61/1000" + (lowEta.ok ? "" : " error=" + lowEta.error));
        LayerBoundResult capB = layerBoundExact(L8, t, L8.Rup, etaCapClaim, 64);
        check("tanaka.cap_bound", capB.bound < Rat(1), "cap d_sq <= " + fmtRat(capB.bound) + " subdiv=" + std::to_string(capB.subdiv));
        Rat loLow = L8.Rlo - Rat(1);
        LayerBoundResult lowB = layerBoundExact(L8, loLow, t, etaLowClaim, 512);
        Rat target = Rat::make(599677, 600000);
        check("tanaka.low_bound", lowB.bound <= target && lowB.bound < Rat(1),
              "low d_sq <= " + fmtRat(lowB.bound) + " <= 599677/600000 subdiv=" + std::to_string(lowB.subdiv));
    }
    // (b) Lassak-style simplex-frame cap sanity checks for n = 5..8, plus the
    //     explicit 1-piece (whole-lens) antipodal witness 4R^2 > 1.
    {
        const std::map<int, Rat> tTable = {
            {5, Rat::make(7, 20)}, {6, Rat::make(3, 8)}, {7, Rat::make(2, 5)}, {8, Rat::make(81, 200)}};
        for (int n = 5; n <= 8; ++n) {
            Lens Ln = makeLens(n);
            Rat claim = Rat::make(n - 1, n + 1);
            auto gens = simplexFrame(n - 1);
            EtaResult er = etaForGenerators(gens);
            check("lassak.eta.n" + std::to_string(n), er.ok && er.etaCeil <= claim,
                  "simplex-frame eta(ceil)=" + fmtRat(er.etaCeil) + " <= " + claim.str());
            Rat t = tTable.at(n);
            LayerBoundResult cb = layerBoundExact(Ln, t, Ln.Rup, claim, 128);
            check("lassak.cap.n" + std::to_string(n), cb.bound < Rat(1),
                  "cap d_sq <= " + fmtRat(cb.bound) + " at t=" + t.str());
            Rat witness = Rat(4) * Ln.R2;  // dist^2 between (R e1,0) and (-R e1,0)
            check("lassak.onepiece_witness.n" + std::to_string(n), witness > Rat(1) && Rat(2) * Ln.R2 < Rat(1),
                  "4R^2=" + witness.str() + " > 1 (antipodal slice pair lies in the lens)");
        }
    }
    // (c) Negative mutation controls: each must be rejected (bound >= 1).
    {
        Lens L8 = makeLens(8);
        Rat t = Rat::make(81, 200);
        Rat etaLowClaim = Rat::make(61, 1000);
        Rat loLow = L8.Rlo - Rat(1);
        LayerBoundResult badT = layerBoundExact(L8, loLow, Rat::make(1, 2), etaLowClaim, 256);
        check("mutation.t_half", !(badT.bound < Rat(1)),
              "t=1/2 low bound=" + fmtRat(badT.bound) + " >= 1 (rejected)");
        LayerBoundResult badMu = layerBoundExact(L8, loLow, t, Rat::make(1, 10), 256);
        check("mutation.mu_weak", !(badMu.bound < Rat(1)),
              "mu=1/10 low bound=" + fmtRat(badMu.bound) + " >= 1 (rejected)");
        auto badGens = axisHalfGens(7, Rat::make(1, 2));
        EtaResult badEta = etaForGenerators(badGens);
        bool rejected = false;
        std::string detail;
        if (badEta.ok) {
            LayerBoundResult badA = layerBoundExact(L8, loLow, t, badEta.etaCeil, 256);
            rejected = !(badA.bound < Rat(1));
            detail = "a=1/2 eta(ceil)=" + fmtRat(badEta.etaCeil) + " low bound=" + fmtRat(badA.bound);
        } else {
            detail = "a=1/2 eta computation failed: " + badEta.error;
        }
        check("mutation.a_half", rejected, detail + " (rejected)");
    }
    if (ok) std::cout << "AUDIT PASS drift=0\n";
    else std::cout << "AUDIT FAIL drift=1\n";
    return ok;
}

// ---------------------------------------------------------------------------
// Floating-point screening (never used for certification).
// ---------------------------------------------------------------------------
static double etaScreenEstimate(const std::vector<Vec>& gens, uint64_t seed) {
    int M = (int)gens.size();
    int d = (int)gens[0].size();
    auto fg = toDoubleGens(gens);
    std::mt19937_64 rng(seed ^ 0x9e3779b97f4a7c15ULL);
    std::normal_distribution<double> gauss(0.0, 1.0);
    const int NS = 2048;
    std::vector<std::vector<double>> samples;
    samples.reserve(NS + M + 2 * d);
    for (int i = 0; i < NS; ++i) {
        std::vector<double> u(d);
        double n2 = 0;
        for (int k = 0; k < d; ++k) { u[k] = gauss(rng); n2 += u[k] * u[k]; }
        if (n2 == 0) continue;
        double inv = 1.0 / std::sqrt(n2);
        for (int k = 0; k < d; ++k) u[k] *= inv;
        samples.push_back(u);
    }
    for (auto& g : fg) {
        double n2 = dotDouble(g, g);
        if (n2 <= 0) continue;
        double inv = 1.0 / std::sqrt(n2);
        std::vector<double> u = g;
        for (auto& x : u) x *= inv;
        samples.push_back(u);
    }
    for (int k = 0; k < d; ++k) {
        std::vector<double> u(d, 0.0), v(d, 0.0);
        u[k] = 1; v[k] = -1;
        samples.push_back(u); samples.push_back(v);
    }
    std::vector<std::vector<int>> groups(M);
    for (int s = 0; s < (int)samples.size(); ++s) {
        int best = 0;
        double bestVal = -1e300;
        for (int j = 0; j < M; ++j) {
            double v = dotDouble(samples[s], fg[j]);
            if (v > bestVal) { bestVal = v; best = j; }
        }
        groups[best].push_back(s);
    }
    double minPair = 1.0;
    for (auto& grp : groups) {
        for (size_t a = 0; a < grp.size(); ++a) {
            for (size_t b = a + 1; b < grp.size(); ++b) {
                double v = dotDouble(samples[grp[a]], samples[grp[b]]);
                if (v < minPair) minPair = v;
            }
        }
    }
    double etaEst = -minPair;
    double etaScreen = etaEst < 0 ? 0.0 : etaEst * 1.10 + 0.02;
    if (etaScreen > 1.0) etaScreen = 1.0;
    return etaScreen;
}
static double rho2Float(double z, double R2f, double Rf) {
    double a = R2f - z * z;
    double b = 1.0 - (Rf - z) * (Rf - z);
    double v = std::min(a, b);
    return v > 0 ? v : 0.0;
}
static double layerBoundFloat(double lo, double hi, double eta, double R2f, double Rf, int grid = 81) {
    double best = 0;
    std::vector<double> zs(grid), rs(grid);
    for (int i = 0; i < grid; ++i) {
        zs[i] = lo + (hi - lo) * i / (grid - 1);
        rs[i] = rho2Float(zs[i], R2f, Rf);
    }
    for (int i = 0; i < grid; ++i) {
        for (int j = 0; j < grid; ++j) {
            double dz = zs[i] - zs[j];
            double v = rs[i] + rs[j] + dz * dz + 2.0 * eta * std::sqrt(rs[i] * rs[j]);
            if (v > best) best = v;
        }
    }
    return best;
}

// ---------------------------------------------------------------------------
// Search.
// ---------------------------------------------------------------------------
struct NearMiss {
    double floatBound = 1e300;
    std::string label;
};
struct SearchConfig {
    int dim = 8;
    int target = 85;
    int layers = 2;
    std::string family = "code";
    int seconds = 60;
    uint64_t seed = 1;
    std::string out = "results";
};
static std::string ratJson(const Rat& r) {
    return "[" + r.numStr() + "," + r.denStr() + "]";
}
static std::string vecJson(const Vec& v) {
    std::string s = "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) s += ","; s += ratJson(v[i]); }
    s += "]";
    return s;
}
static std::string gensJson(const std::vector<Vec>& gens) {
    std::string s = "[";
    for (size_t i = 0; i < gens.size(); ++i) { if (i) s += ","; s += vecJson(gens[i]); }
    s += "]";
    return s;
}
static bool writeWinFile(const std::string& path, const SearchConfig& cfg, const Lens& lens,
                         const std::vector<LayerInput>& layers, const std::vector<LayerCert>& certs,
                         const std::string& label) {
    std::ofstream f(path);
    if (!f) return false;
    int total = 0;
    for (auto& c : certs) total += c.cones;
    f << "{\n";
    f << " \"kind\": \"borsuk-rational-cover\", \"version\": 1,\n";
    f << " \"dim\": " << cfg.dim << ", \"target_parts\": " << cfg.target
      << ", \"total_parts\": " << total << ", \"layers\": " << cfg.layers << ",\n";
    f << " \"family\": \"" << cfg.family << "\", \"label\": \"" << label << "\", \"seed\": " << cfg.seed << ",\n";
    f << " \"R2\": " << ratJson(lens.R2) << ", \"eta_scale\": 1000000,\n";
    f << " \"layer_bounds\": [";
    for (size_t i = 0; i < certs.size(); ++i) {
        if (i) f << ",";
        f << "\n  {\"role\": \"" << certs[i].role << "\", \"cones\": " << certs[i].cones
          << ", \"eta\": " << ratJson(certs[i].etaUsed)
          << ", \"z_lo\": " << ratJson(layers[i].lo)
          << ", \"z_hi\": " << ratJson(layers[i].hi)
          << ", \"bound_num\": " << certs[i].bound.numStr()
          << ", \"bound_den\": " << certs[i].bound.denStr()
          << ", \"subdivisions\": " << certs[i].subdiv << "}";
    }
    f << "\n ],\n";
    // Role-specific generator arrays in layer order: cap, mid (if present), low.
    for (size_t i = 0; i < layers.size(); ++i) {
        f << " \"" << layers[i].role << "_generators\": " << gensJson(layers[i].gens) << ",\n";
    }
    f << " \"certified\": true\n}\n";
    return (bool)f;
}

static std::vector<std::string> allowedTypeNames(const std::string& fam) {
    if (fam == "simplex-axis-half") return {"simplex", "posaxes", "axis-half", "code"};
    if (fam == "code") return {"code", "simplex", "axis-half"};
    if (fam == "axis-half") return {"axis-half", "axis", "half", "code"};
    if (fam == "axis") return {"axis", "code"};
    if (fam == "half") return {"half", "code"};
    if (fam == "cube") return {"cube", "code"};
    if (fam == "roots") return {"roots", "code", "simplex"};
    if (fam == "mixed") return {"axis-half", "roots", "axis", "half", "code", "simplex"};
    if (fam == "simplex") return {"simplex", "code"};
    return {"code", "simplex", "axis-half", "roots", "axis", "half"};  // general / unknown
}
static int fixedTypeCount(const std::string& type, int d, int& n) {
    if (type == "simplex") return d + 1;
    if (type == "posaxes") return d;
    if (type == "axis") return 2 * d;
    if (type == "half") return 1 << (d - 1);
    if (type == "axis-half") return 2 * d + (1 << (d - 1));
    if (type == "cube") return 1 << d;
    if (type == "roots") return 2 * d * (d - 1);
    n = n;
    return -1;  // code (flexible)
}
static bool knownFamily(const std::string& fam) {
    static const std::set<std::string> known = {
        "simplex-axis-half", "code", "axis-half", "axis", "half", "cube", "roots", "mixed", "simplex", "general"};
    return known.count(fam) != 0;
}

static int runSearch(const SearchConfig& cfg) {
    Lens lens = makeLens(cfg.dim);
    int d = cfg.dim - 1;
    fs::create_directories(cfg.out);
    std::cout << "search dim=" << cfg.dim << " target_parts=" << cfg.target
              << " layers=" << cfg.layers << " family=" << cfg.family
              << " seed=" << cfg.seed << " seconds=" << cfg.seconds << " out=" << cfg.out << "\n";
    std::mt19937_64 rng(cfg.seed * 2654435761ULL + 12345ULL);
    auto tStart = std::chrono::steady_clock::now();
    auto deadline = tStart + std::chrono::seconds(cfg.seconds);
    std::map<std::string, double> etaFloatCache;
    std::map<std::string, EtaResult> etaExactCache;
    std::map<std::string, std::vector<Vec>> codeCache;
    std::vector<NearMiss> nearMisses;
    long long tried = 0, exactTried = 0;
    double bestFloat = 1e300;
    std::string bestLabel;
    bool winFound = false;
    std::string winPath;
    auto aGrid = std::vector<Rat>{Rat::make(1, 2), Rat(1), Rat::make(3, 2), Rat(2), Rat::make(5, 2),
                                  Rat(3), Rat::make(7, 4), Rat::make(9, 4), Rat::make(11, 5), Rat::make(16, 7)};
    auto qGrid = std::vector<int>{8, 12, 16, 20, 24, 32, 40, 50, 64};
    std::vector<std::string> typeNames = allowedTypeNames(cfg.family);
    auto writeProgress = [&](bool final) {
        std::ofstream f(fs::path(cfg.out) / (final ? "progress.json" : "progress.json"));
        if (!f) return;
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - tStart).count();
        f << "{\"dim\": " << cfg.dim << ", \"target_parts\": " << cfg.target
          << ", \"layers\": " << cfg.layers << ", \"family\": \"" << cfg.family
          << "\", \"seed\": " << cfg.seed << ", \"tried\": " << tried
          << ", \"exact_tried\": " << exactTried
          << ", \"elapsed_seconds\": " << el
          << ", \"best_float_bound\": " << bestFloat
          << ", \"best_candidate\": \"" << bestLabel << "\""
          << ", \"win_found\": " << (winFound ? "true" : "false") << "}\n";
    };
    auto recordNear = [&](double fb, const std::string& label) {
        if (fb < bestFloat) { bestFloat = fb; bestLabel = label; }
        if (fb > 1.20) return;
        nearMisses.push_back({fb, label});
        std::sort(nearMisses.begin(), nearMisses.end(),
                  [](const NearMiss& a, const NearMiss& b) { return a.floatBound < b.floatBound; });
        if ((int)nearMisses.size() > 20) nearMisses.resize(20);
    };
    auto getEtaFloat = [&](const std::vector<Vec>& gens) {
        std::string key = gensKey(gens);
        auto it = etaFloatCache.find(key);
        if (it != etaFloatCache.end()) return it->second;
        double e = etaScreenEstimate(gens, cfg.seed + 777);
        etaFloatCache[key] = e;
        return e;
    };
    auto getCode = [&](int M, uint64_t variant) {
        int Q = qGrid[variant % qGrid.size()];
        uint64_t sd = cfg.seed * 1000003ULL + variant * 7919ULL + (uint64_t)M * 104729ULL;
        std::string key = "code:d=" + std::to_string(d) + ":M=" + std::to_string(M) + ":v=" + std::to_string(variant);
        auto it = codeCache.find(key);
        if (it != codeCache.end()) return it->second;
        auto g = codeGens(d, M, sd, Q);
        codeCache[key] = g;
        return g;
    };
    long long iter = 0;
    double lastProgress = 0;
    while (true) {
        if ((iter & 15) == 0) {
            auto now = std::chrono::steady_clock::now();
            if (now >= deadline) break;
            double el = std::chrono::duration<double>(now - tStart).count();
            if (el - lastProgress > 4.0) { writeProgress(false); lastProgress = el; }
        }
        ++iter;
        // Choose a plan: a generator type per layer, with a random a for axis
        // families and code counts filling the target exactly.
        int Lcount = cfg.layers;
        std::vector<std::string> types(Lcount);
        std::vector<std::optional<Rat>> avals(Lcount);
        std::vector<int> counts(Lcount, -1);
        int fixedSum = 0, codeLayers = 0;
        for (int li = 0; li < Lcount; ++li) {
            // Bias: force a code layer in most plans so the target is reachable.
            std::string tp;
            if ((rng() % 100) < 45) tp = "code";
            else tp = typeNames[rng() % typeNames.size()];
            types[li] = tp;
            if (tp == "code") { ++codeLayers; continue; }
            int dummy = 0;
            int c = fixedTypeCount(tp, d, dummy);
            counts[li] = c;
            fixedSum += c;
            if (tp == "axis" || tp == "axis-half") {
                if ((rng() % 100) < 70) avals[li] = aGrid[rng() % aGrid.size()];
                else {
                    long long qq = (long long)qGrid[rng() % qGrid.size()];
                    long long pp = 1 + (long long)(rng() % (unsigned long long)(4 * qq));
                    avals[li] = Rat::make((i128)pp, (i128)qq);
                }
            }
        }
        int remaining = cfg.target - fixedSum;
        if (codeLayers == 0) {
            if (remaining != 0) continue;
        } else {
            if (remaining < 3 * codeLayers) continue;
            // random composition of remaining into codeLayers parts >= 3
            std::vector<int> cuts2;
            int rem = remaining - 3 * codeLayers;
            std::vector<int> extra(codeLayers, 0);
            for (int s = 0; s < rem; ++s) extra[rng() % codeLayers]++;
            int ci = 0;
            for (int li = 0; li < Lcount; ++li) if (types[li] == "code") counts[li] = 3 + extra[ci++];
        }
        // Materialise generator sets.
        std::vector<std::vector<Vec>> layerGens(Lcount);
        std::vector<std::string> layerLabel(Lcount);
        bool badPlan = false;
        for (int li = 0; li < Lcount; ++li) {
            const std::string& tp = types[li];
            std::vector<Vec> g;
            std::string lab = tp;
            if (tp == "code") {
                uint64_t variant = rng() % 64;
                g = getCode(counts[li], variant);
                lab += "(M=" + std::to_string(counts[li]) + ",v=" + std::to_string(variant) + ")";
            } else if (tp == "simplex") g = simplexFrame(d);
            else if (tp == "posaxes") g = positiveAxes(d);
            else if (tp == "axis") { Rat a = avals[li].value_or(Rat(2)); g = axisGens(d, a); lab += "(a=" + a.str() + ")"; }
            else if (tp == "half") g = halfCubeGens(d);
            else if (tp == "cube") g = fullCubeGens(d);
            else if (tp == "roots") g = rootsDGens(d);
            else if (tp == "axis-half") { Rat a = avals[li].value_or(Rat::make(59, 25)); g = axisHalfGens(d, a); lab += "(a=" + a.str() + ")"; }
            else badPlan = true;
            if ((int)g.size() != counts[li] && tp != "code") { /* fixed types: size is the fixed count */ }
            if ((int)g.size() > 127) badPlan = true;  // DD mask limit
            layerGens[li] = g;
            layerLabel[li] = lab;
        }
        if (badPlan) continue;
        // Cuts.
        double zlo = lens.Rlo.toDouble() - 1.0;
        double zhi = lens.Rup.toDouble();
        auto randCutRat = [&](double loF, double hiF) {
            int klo = (int)std::ceil(loF * 200.0);
            int khi = (int)std::floor(hiF * 200.0);
            if (khi <= klo) return Rat(0);
            int k = klo + (int)(rng() % (unsigned long long)(khi - klo + 1));
            return Rat::make((i128)k, (i128)200);
        };
        std::vector<Rat> cuts;
        if (Lcount == 2) {
            cuts.push_back(randCutRat(zlo + 0.08, zhi - 0.05));
        } else {
            Rat c1 = randCutRat(zlo + 0.08, zhi - 0.12);
            Rat c2 = randCutRat(c1.toDouble() + 0.05, zhi - 0.05);
            if (!(c1 < c2)) continue;
            cuts = {c1, c2};
        }
        ++tried;
        // Float screening.
        std::vector<double> boundsF;
        {
            double loF = zlo;
            for (int li = 0; li < Lcount; ++li) {
                double hiF = (li < (int)cuts.size()) ? cuts[li].toDouble() : zhi;
                // layer order in screening: bottom first.  Map layers: li=0 is low.
                double eta = getEtaFloat(layerGens[li]);
                boundsF.push_back(layerBoundFloat(loF, hiF, eta, lens.R2f, lens.Rf, 61));
                loF = hiF;
            }
        }
        double fb = 0;
        for (double v : boundsF) fb = std::max(fb, v);
        std::string label = "layers=" + std::to_string(Lcount);
        for (int li = 0; li < Lcount; ++li) label += " L" + std::to_string(li) + "=" + layerLabel[li];
        for (auto& c : cuts) label += " cut=" + c.str();
        recordNear(fb, label);
        if (fb < 1.0) {
            // Top-quartile float candidates are rare; record happens above.
        }
        if (!(fb < 0.995)) continue;
        // Exact certification attempt.
        if (std::chrono::steady_clock::now() > deadline - std::chrono::seconds(2)) break;
        ++exactTried;
        std::vector<LayerInput> inputs;
        std::vector<std::string> roles;
        if (Lcount == 2) roles = {"low", "cap"};
        else roles = {"low", "mid", "cap"};
        Rat loCur = lens.Rlo - Rat(1);
        for (int li = 0; li < Lcount; ++li) {
            Rat hiCur = (li < (int)cuts.size()) ? cuts[li] : lens.Rup;
            LayerInput in;
            in.role = roles[li];
            in.gens = layerGens[li];
            in.lo = loCur;
            in.hi = hiCur;
            inputs.push_back(in);
            loCur = hiCur;
        }
        // Exact etas (cached by generator key).
        bool etaOkAll = true;
        for (auto& in : inputs) {
            std::string key = gensKey(in.gens);
            auto it = etaExactCache.find(key);
            EtaResult er;
            if (it == etaExactCache.end()) {
                er = etaForGenerators(in.gens, 1000000, &deadline);
                etaExactCache[key] = er;
            } else er = it->second;
            if (!er.ok) { etaOkAll = false; break; }
            in.etaClaim = er.etaCeil;
            in.etaAlreadyVerified = true;  // DD just ran on these exact generators
        }
        if (!etaOkAll) continue;
        std::vector<LayerCert> certs;
        bool allOk = false;
        try { allOk = certifyLayers(lens, inputs, certs, 1024, &deadline); }
        catch (const std::exception&) { continue; }
        if (!allOk) continue;
        // Certified win.
        int totalParts = 0;
        for (auto& c : certs) totalParts += c.cones;
        if (totalParts != cfg.target) continue;
        std::string fname = (fs::path(cfg.out) /
            ("WIN_b" + std::to_string(cfg.dim) + "_parts" + std::to_string(totalParts) +
             "_" + cfg.family + ".json")).string();
        if (writeWinFile(fname, cfg, lens, inputs, certs, label)) {
            winFound = true;
            winPath = fname;
            std::cout << "WIN certified parts=" << totalParts << " file=" << fname << " label=" << label << "\n";
            break;
        }
    }
    writeProgress(true);
    {
        std::ofstream f(fs::path(cfg.out) / "best_near_misses.json");
        if (f) {
            f << "[\n";
            for (size_t i = 0; i < nearMisses.size(); ++i) {
                if (i) f << ",\n";
                f << " {\"float_bound\": " << nearMisses[i].floatBound << ", \"label\": \"" << nearMisses[i].label << "\"}";
            }
            f << "\n]\n";
        }
    }
    {
        std::ofstream f(fs::path(cfg.out) / "SUMMARY.md");
        if (f) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - tStart).count();
            f << "# Borsuk search summary\n\n";
            f << "- Dimension n = " << cfg.dim << "\n";
            f << "- Target parts = " << cfg.target << " (record to beat: b(" << cfg.dim << ") <= " << (cfg.target + 1) << ")\n";
            f << "- Layers = " << cfg.layers << ", family = " << cfg.family << ", seed = " << cfg.seed << "\n";
            f << "- Seconds run = " << el << ", candidates tried = " << tried << ", exact attempts = " << exactTried << "\n";
            f << "- Best float screening bound = " << bestFloat << " (" << bestLabel << ")\n";
            f << "- Win found = " << (winFound ? "yes" : "no") << (winFound ? (" (`" + winPath + "`, exact rational certified, d_sq < 1 in every layer)") : "") << "\n";
            if (!nearMisses.empty()) {
                f << "\n## Closest near misses (float screening only)\n\n";
                for (auto& nm : nearMisses) f << "- " << nm.floatBound << " : " << nm.label << "\n";
            }
        }
    }
    std::cout << "search done tried=" << tried << " exact=" << exactTried
              << " best_float=" << bestFloat << " win=" << (winFound ? "yes" : "no") << "\n";
    return winFound ? 0 : 0;
}

static void printUsage() {
    std::cout << "Usage:\n"
              << "  borsuk_cert --audit\n"
              << "  borsuk_cert --mode search --dim <5|6|7|8> [--target-parts N] [--layers <2|3>]\n"
              << "      [--family NAME] [--seconds S] [--seed S] [--out DIR]\n"
              << "Families: simplex-axis-half, code, axis-half, axis, half, cube, roots, mixed, simplex, general\n";
}

int main(int argc, char** argv) {
    try {
        bool audit = false;
        std::string mode;
        SearchConfig cfg;
        bool dimSet = false;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            auto needVal = [&](const char* flag) -> std::string {
                if (i + 1 >= argc) throw std::invalid_argument(std::string("missing value for ") + flag);
                return argv[++i];
            };
            if (a == "--audit") audit = true;
            else if (a == "--mode") mode = needVal("--mode");
            else if (a == "--dim") { cfg.dim = std::stoi(needVal("--dim")); dimSet = true; }
            else if (a == "--target-parts") cfg.target = std::stoi(needVal("--target-parts"));
            else if (a == "--layers") cfg.layers = std::stoi(needVal("--layers"));
            else if (a == "--family") cfg.family = needVal("--family");
            else if (a == "--seconds") cfg.seconds = std::stoi(needVal("--seconds"));
            else if (a == "--seed") cfg.seed = std::stoull(needVal("--seed"));
            else if (a == "--out") cfg.out = needVal("--out");
            else if (a == "--help" || a == "-h") { printUsage(); return 0; }
            else throw std::invalid_argument("unknown argument: " + a);
        }
        if (audit || mode == "audit" || mode.empty()) {
            if (!audit && mode.empty() && dimSet) {
                // treat bare --dim invocation as search below
            } else if (audit || mode == "audit") {
                return runAudit() ? 0 : 1;
            }
        }
        if (mode == "search" || dimSet) {
            if (cfg.dim < 5 || cfg.dim > 8) {
                std::cerr << "error: --dim must be in {5,6,7,8}\n";
                return 2;
            }
            if (!knownFamily(cfg.family)) {
                std::cerr << "error: unknown family '" << cfg.family << "'\n";
                printUsage();
                return 2;
            }
            if (cfg.layers != 2 && cfg.layers != 3) {
                std::cerr << "error: --layers must be 2 or 3\n";
                return 2;
            }
            static const std::map<int, int> defaults = {{5, 11}, {6, 30}, {7, 44}, {8, 85}};
            // target default applies only when the caller did not set it;
            // detect by comparing with the struct default is fragile, so use
            // the standing-record-minus-one for the requested dimension when
            // target equals the 8-dimensional default and dim != 8.
            if (cfg.dim != 8 && cfg.target == 85) cfg.target = defaults.at(cfg.dim);
            return runSearch(cfg);
        }
        printUsage();
        return 2;
    } catch (const std::exception& ex) {
        std::cerr << "error: " << ex.what() << "\n";
        return 2;
    }
}


