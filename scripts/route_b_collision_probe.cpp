// Experiment 2 (Route B / Subgoal B2):
// Exact and empirical two-segment collision inner-product & per-row excess audit.
// Matches singletaps RawInteger.lean exact numerator convention:
//   code [] = 0
//   code (false :: w) = code w
//   code (true  :: w) = 2^|w| + 3 * code w
//   code (u ++ v)     = 2^|v| * code u + 3^(ones u) * code v   (digits p q)
//
// Three complementary tests:
//   1. Exact DP two-segment inner-product & energy audit for full binomial blocks
//      (t, r) in low-ratio (188,6), (156,6), intermediate/support-841 (48,6), (36,6),
//      (24,6), (18,6), (12,4), (16,4), and regular control (29,6).
//      Verifies exact identity:
//        moment2(join p p) == moment2(p) * <law p, convolve (law p) (shiftNoise p p)>
//      and computes drop2, shortfall, and per-row excess delta_2 = 0.5*(E_{pp} - 2*shortfall).
//   2. Adversarial sparse / structured low-ratio stress tests on (188,6) and (156,6)
//      (periodic spacing j ≡ 0 mod 6 / mod 18, and random sub-alphabets N in {200, 729, 5000})
//      to test whether removing singletaps's LongRow gates allows delta_2 > 0!
//   3. >= 10^8 real odd-integer Collatz trajectory empirical slice test (24 threads,
//      __uint128_t overflow checks), extracting real parity words for fixed (t, r) slices.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

static inline uint64_t pow3_u64(int r) {
    uint64_t v = 1;
    for (int i = 0; i < r; ++i) v *= 3;
    return v;
}

static inline uint64_t pow2_mod(int e, uint64_t mod) {
    uint64_t r = 1, b = 2 % mod;
    while (e > 0) {
        if (e & 1) r = static_cast<uint64_t>((__uint128_t)r * b % mod);
        b = static_cast<uint64_t>((__uint128_t)b * b % mod);
        e >>= 1;
    }
    return r;
}

static inline __uint128_t binom_u128(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    __uint128_t res = 1;
    for (int i = 1; i <= k; ++i) {
        res = res * static_cast<__uint128_t>(n - k + i) / static_cast<__uint128_t>(i);
    }
    return res;
}

static inline std::string u128_to_str(__uint128_t x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + (x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

// Compute RawInteger.lean code(w) mod M for a bit vector w (false=0, true=1).
// Recurrence: code(u ++ [b]) = 2 * code(u) + 3^(ones u) * bit(b).
// Wait: check RawInteger.lean:
//   code (false::w) = code w
//   code (true::w)  = 2^|w| + 3*code w
//   code (u ++ [b]) = 2*code(u) + 3^(ones u)*bit(b)   (matches line 37-38 of RawInteger.lean!).
// So left-to-right works cleanly!
static inline uint64_t word_code_mod(const std::vector<uint8_t>& w, uint64_t mod) {
    uint64_t c = 0;
    uint64_t p3 = 1 % mod;
    for (uint8_t b : w) {
        c = (2 * c) % mod;
        if (b) {
            c = (c + p3) % mod;
            p3 = (p3 * 3) % mod;
        }
    }
    return c;
}

struct DPResult {
    int t, r;
    bool is_regular;
    double size;
    double energy_p;
    double shortfall_p;
    double energy_pp;
    double moment2_p;
    double moment2_pp;
    double inner_prod_exact;     // m2_pp / m2_p
    double inner_prod_identity_err;
    double drop2_lower;          // 2*(2*E_p - E_pp)
    double delta_1;              // E_p - shortfall_p
    double delta_2;              // 0.5*(E_pp - 2*shortfall_p)
};

// Exact DP over residues mod 3^M for all length-t words with <= max_r ones.
// Using __uint128_t if counts fit (for (188,6), C(188,6) ~ 5.5e10, easily fits uint64_t / u128!).
// For (188,6), M = 2*r = 12 => 3^12 = 531,441. We can compute cur[r][c] in ~0.3s!
static DPResult exact_binomial_dp(int t, int r) {
    uint64_t M1 = pow3_u64(r);
    uint64_t M2 = M1 * M1;  // 3^(2r)

    // Exact DP on double? Counts for (188, 6) are <= C(188,6) = 55,610,032,740 (~5.5e10),
    // exact in uint64_t! And for (376, 12), C(376,12) ~ 1.2e22, exact in __uint128_t!
    // Wait: to get join p p (where EACH half of length t has EXACTLY r ones),
    // we only need the single-block distribution mod 3^(2r)!
    // Proof: let P(c) be count of length-t, r-one words with code(w) ≡ c (mod 3^(2r)).
    // Then for (a, b) with a ≡ b (mod 3^r):
    //   2^t * a + 3^r * b1 ≡ 2^t * b + 3^r * b2 (mod 3^(2r))
    //   <=> b2 - b1 ≡ 2^t * ((a - b) / 3^r) (mod 3^r).
    // That computes BOTH moment2_p, moment2_pp, AND the exact inner product directly from
    // the single-block histogram mod 3^(2r) in O(t * r * 3^(2r))!
    std::vector<uint64_t> cur((r + 1) * M2, 0);
    std::vector<uint64_t> nxt((r + 1) * M2, 0);
    cur[0] = 1;

    std::vector<uint64_t> p3(r + 1, 1);
    for (int k = 1; k <= r; ++k) p3[k] = p3[k - 1] * 3;

    // Precompute next indices for speed.
    for (int step = 0; step < t; ++step) {
        std::fill(nxt.begin(), nxt.end(), 0);
        int rmax = std::min(r, step);
        for (int k = 0; k <= rmax; ++k) {
            const uint64_t* src = &cur[k * M2];
            uint64_t* dst0 = &nxt[k * M2];
            uint64_t* dst1 = (k < r) ? &nxt[(k + 1) * M2] : nullptr;
            uint64_t add = p3[k];
            for (uint64_t c = 0; c < M2; ++c) {
                uint64_t val = src[c];
                if (!val) continue;
                uint64_t c2 = c + c;
                if (c2 >= M2) c2 -= M2;
                dst0[c2] += val;
                if (dst1) {
                    uint64_t c3 = c2 + add;
                    if (c3 >= M2) c3 -= M2;
                    dst1[c3] += val;
                }
            }
        }
        cur.swap(nxt);
    }

    const uint64_t* hist2 = &cur[r * M2];
    __uint128_t total_check = 0;
    for (uint64_t c = 0; c < M2; ++c) total_check += hist2[c];
    __uint128_t expected = binom_u128(t, r);
    if (total_check != expected) {
        std::cerr << "FATAL: DP count mismatch for (" << t << "," << r << "): "
                  << u128_to_str(total_check) << " vs " << u128_to_str(expected) << "\n";
        std::exit(2);
    }

    double N = static_cast<double>(expected);
    // Single-block histogram mod M1 = 3^r:
    std::vector<double> law1(M1, 0.0);
    for (uint64_t q = 0; q < M1; ++q) {
        uint64_t base = q * M1;
        for (uint64_t s = 0; s < M1; ++s) {
            law1[s] += static_cast<double>(hist2[base + s]);
        }
    }
    for (uint64_t s = 0; s < M1; ++s) law1[s] /= N;

    double m2_p = 0.0;
    for (uint64_t s = 0; s < M1; ++s) m2_p += law1[s] * law1[s];

    // Exact shiftNoise distribution on ring M1 = 3^r from hist2!
    // For each s mod M1, pairs (a, b) with a = q1*M1 + s, b = q2*M1 + s give
    // shift = 2^t * (q1 - q2) mod M1.
    uint64_t pairs_p = 0;
    double pairs_p_d = 0.0;
    std::vector<double> noise_cnt(M1, 0.0);
    uint64_t w2t = pow2_mod(t, M1);

    // Build shift table using FFT? No, M1 <= 729 so direct O(M1^2) per fiber is tiny (729^2 = 5e5),
    // and we can sum over s FIRST to get total autocorrelation C(dq) = sum_s sum_{q} f(s,q+dq) f(s,q)!
    std::vector<double> auto_q(M1, 0.0);
    for (uint64_t s = 0; s < M1; ++s) {
        // Only nonzero q's matter (actually for sparse s, still fast).
        for (uint64_t q1 = 0; q1 < M1; ++q1) {
            double h1 = static_cast<double>(hist2[q1 * M1 + s]);
            if (h1 == 0.0) continue;
            for (uint64_t q2 = 0; q2 < M1; ++q2) {
                double h2 = static_cast<double>(hist2[q2 * M1 + s]);
                if (h2 == 0.0) continue;
                uint64_t dq = (q1 >= q2) ? (q1 - q2) : (q1 + M1 - q2);
                auto_q[dq] += h1 * h2;
                pairs_p_d += h1 * h2;
            }
        }
    }
    (void)pairs_p;
    for (uint64_t dq = 0; dq < M1; ++dq) {
        uint64_t y = static_cast<uint64_t>((__uint128_t)w2t * dq % M1);
        noise_cnt[y] += auto_q[dq];
    }
    std::vector<double> noise(M1, 0.0);
    for (uint64_t y = 0; y < M1; ++y) noise[y] = noise_cnt[y] / pairs_p_d;

    // Translated inner product: I = sum_y noise[y] * sum_x law1[x] * law1[(x + y) % M1].
    std::vector<double> trans(M1, 0.0);
    for (uint64_t y = 0; y < M1; ++y) {
        if (noise[y] == 0.0) continue;
        double s = 0.0;
        for (uint64_t x = 0; x < M1; ++x) {
            uint64_t xy = x + y;
            if (xy >= M1) xy -= M1;
            s += law1[x] * law1[xy];
        }
        trans[y] = s;
    }
    double inner_prod = 0.0;
    for (uint64_t y = 0; y < M1; ++y) inner_prod += noise[y] * trans[y];

    // Cross-check m2_pp directly by convolving law1 with itself via join digits!
    // Wait: pairs(join p p) = sum_y noise_cnt[y] * (sum_x law1[x] * law1[x+y] * N^2)
    // Independently check via exact distribution of (2^t * a + 3^r * b) mod 3^(2r):
    //   for each pair (a_mod, b_mod) with a_mod = q1*M1 + s:
    //   join_mod = (w2t*s + (w2t*q1 + b1) * M1) mod M2,
    //   wait: even better, compute exact law of (w2t*a + M1*b) mod M2 directly in O(M2 * M1)
    //   by grouping b by (b mod M1)!
    //   Since (2^t * a + M1 * b) mod M2 only depends on (a mod M2) and (b mod M1)!
    std::vector<double> join_law(M2, 0.0);
    uint64_t w2t_M2 = pow2_mod(t, M2);
    double invN2 = 1.0 / (N * N);
    for (uint64_t a = 0; a < M2; ++a) {
        double ha = static_cast<double>(hist2[a]);
        if (ha == 0.0) continue;
        uint64_t wa = static_cast<uint64_t>((__uint128_t)w2t_M2 * a % M2);
        uint64_t base_s = wa % M1;
        uint64_t base_q = wa / M1;
        for (uint64_t b = 0; b < M1; ++b) {
            double lb = law1[b];
            if (lb == 0.0) continue;
            uint64_t jq = base_q + b;
            if (jq >= M1) jq -= M1;
            join_law[jq * M1 + base_s] += (ha / N) * lb;
        }
    }
    (void)invN2;
    double m2_pp_direct = 0.0;
    for (uint64_t z = 0; z < M2; ++z) m2_pp_direct += join_law[z] * join_law[z];
    double m2_pp_formula = m2_p * inner_prod;
    double id_err = std::fabs(m2_pp_direct - m2_pp_formula) / std::max(1e-30, m2_pp_direct);

    double log3 = std::log(3.0);
    double ep = std::log(static_cast<double>(M1) * m2_p);
    double epp = std::log(static_cast<double>(M2) * m2_pp_direct);
    double sf = std::max(0.0, r * log3 - std::log(N));

    DPResult res;
    res.t = t;
    res.r = r;
    res.is_regular = (t <= 8 * r && 2 * r <= t);
    res.size = N;
    res.energy_p = ep;
    res.shortfall_p = sf;
    res.energy_pp = epp;
    res.moment2_p = m2_p;
    res.moment2_pp = m2_pp_direct;
    res.inner_prod_exact = inner_prod;
    res.inner_prod_identity_err = id_err;
    res.drop2_lower = 2.0 * (2.0 * ep - epp);
    res.delta_1 = ep - sf;
    res.delta_2 = 0.5 * (epp - 2.0 * sf);
    return res;
}

// Evaluate exact collision energy & two-segment energy for an explicit sub-alphabet of (t, r)
struct SparseResult {
    std::string label;
    int t, r;
    size_t alphabet_size;
    double energy_p;
    double shortfall_p;
    double energy_pp;
    double delta_1;
    double delta_2;
    double inner_prod_err;
};

static SparseResult eval_alphabet(const std::string& label, int t, int r,
                                  const std::vector<std::vector<uint8_t>>& words) {
    uint64_t M1 = pow3_u64(r);
    uint64_t M2 = M1 * M1;
    uint64_t w2t_M2 = pow2_mod(t, M2);
    size_t N = words.size();

    std::vector<double> hist2(M2, 0.0);
    std::vector<double> law1(M1, 0.0);
    for (const auto& w : words) {
        uint64_t c2 = word_code_mod(w, M2);
        hist2[c2] += 1.0;
        law1[c2 % M1] += 1.0;
    }
    for (uint64_t x = 0; x < M1; ++x) law1[x] /= static_cast<double>(N);
    double m2_p = 0.0;
    for (uint64_t x = 0; x < M1; ++x) m2_p += law1[x] * law1[x];

    // Direct join law mod M2
    std::vector<double> join_law(M2, 0.0);
    for (uint64_t a = 0; a < M2; ++a) {
        if (hist2[a] == 0.0) continue;
        double la = hist2[a] / static_cast<double>(N);
        uint64_t wa = static_cast<uint64_t>((__uint128_t)w2t_M2 * a % M2);
        uint64_t s = wa % M1, q = wa / M1;
        for (uint64_t b = 0; b < M1; ++b) {
            if (law1[b] == 0.0) continue;
            uint64_t jq = q + b;
            if (jq >= M1) jq -= M1;
            join_law[jq * M1 + s] += la * law1[b];
        }
    }
    double m2_pp = 0.0;
    for (uint64_t z = 0; z < M2; ++z) m2_pp += join_law[z] * join_law[z];

    // Verify shift-noise inner product identity
    uint64_t w2t = pow2_mod(t, M1);
    std::vector<double> noise(M1, 0.0);
    double pairs_p = 0.0;
    for (uint64_t s = 0; s < M1; ++s) {
        std::vector<std::pair<uint64_t, double>> nz;
        for (uint64_t q = 0; q < M1; ++q) {
            double v = hist2[q * M1 + s];
            if (v > 0.0) nz.push_back({q, v});
        }
        for (auto [q1, h1] : nz) {
            for (auto [q2, h2] : nz) {
                uint64_t dq = (q1 >= q2) ? (q1 - q2) : (q1 + M1 - q2);
                uint64_t y = static_cast<uint64_t>((__uint128_t)w2t * dq % M1);
                noise[y] += h1 * h2;
                pairs_p += h1 * h2;
            }
        }
    }
    double ip = 0.0;
    for (uint64_t y = 0; y < M1; ++y) {
        if (noise[y] == 0.0) continue;
        double py = noise[y] / pairs_p;
        double tr = 0.0;
        for (uint64_t x = 0; x < M1; ++x) {
            uint64_t xy = x + y;
            if (xy >= M1) xy -= M1;
            tr += law1[x] * law1[xy];
        }
        ip += py * tr;
    }
    double err = std::fabs(m2_pp - m2_p * ip) / std::max(1e-30, m2_pp);

    double log3 = std::log(3.0);
    double ep = std::log(static_cast<double>(M1) * m2_p);
    double epp = std::log(static_cast<double>(M2) * m2_pp);
    double sf = std::max(0.0, r * log3 - std::log(static_cast<double>(N)));
    return {label, t, r, N, ep, sf, epp, ep - sf, 0.5 * (epp - 2.0 * sf), err};
}

static std::vector<std::vector<uint8_t>> generate_periodic_subset(int t, int r, int stride,
                                                                  size_t max_words) {
    std::vector<int> pos;
    for (int j = 0; j < t; j += stride) pos.push_back(j);
    std::vector<std::vector<uint8_t>> out;
    std::vector<int> chosen(r);
    auto dfs = [&](auto& self, int idx, int start) -> void {
        if (out.size() >= max_words) return;
        if (idx == r) {
            std::vector<uint8_t> w(t, 0);
            for (int p : chosen) w[p] = 1;
            out.push_back(std::move(w));
            return;
        }
        int need = r - idx;
        for (int i = start; i + need <= static_cast<int>(pos.size()); ++i) {
            chosen[idx] = pos[i];
            self(self, idx + 1, i + 1);
            if (out.size() >= max_words) return;
        }
    };
    dfs(dfs, 0, 0);
    return out;
}

static std::vector<std::vector<uint8_t>> generate_random_subset(int t, int r, size_t nwords,
                                                                uint64_t seed) {
    std::mt19937_64 rng(seed);
    std::vector<int> idx(t);
    for (int i = 0; i < t; ++i) idx[i] = i;
    std::vector<std::vector<uint8_t>> out;
    out.reserve(nwords);
    for (size_t k = 0; k < nwords; ++k) {
        std::vector<uint8_t> w(t, 0);
        // Partial Fisher-Yates for r distinct ones
        for (int i = 0; i < r; ++i) {
            std::uniform_int_distribution<int> dist(i, t - 1);
            int j = dist(rng);
            std::swap(idx[i], idx[j]);
            w[idx[i]] = 1;
        }
        out.push_back(std::move(w));
    }
    return out;
}

// Empirically collect real odd-integer Collatz shortcut trajectories (10^8 odd integers).
struct EmpSlice {
    int t, r;
    uint64_t M1;
    uint64_t M2;
    std::vector<uint64_t> hist2;
    uint64_t count;
};

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== TEST 1: Exact DP Binomial Two-Segment Inner-Product Audit ===\n";
    std::vector<std::pair<int, int>> configs = {
        {12, 4}, {16, 4}, {18, 6}, {24, 6}, {29, 6}, {36, 6}, {48, 6}, {156, 6}, {188, 6}
    };
    std::vector<DPResult> dp_results;
    double max_dp_err = 0.0;
    for (auto [t, r] : configs) {
        auto r0 = std::chrono::steady_clock::now();
        DPResult res = exact_binomial_dp(t, r);
        auto r1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(r1 - r0).count();
        max_dp_err = std::max(max_dp_err, res.inner_prod_identity_err);
        dp_results.push_back(res);
        std::cout << "(t=" << std::setw(3) << t << ", r=" << r << ", reg=" << (res.is_regular ? "Y" : "N")
                  << ") N=" << std::scientific << std::setprecision(3) << res.size
                  << std::fixed << std::setprecision(6)
                  << " E_p=" << res.energy_p
                  << " E_pp=" << res.energy_pp
                  << " sf=" << res.shortfall_p
                  << " d1=" << res.delta_1
                  << " d2=" << res.delta_2
                  << " id_err=" << std::scientific << std::setprecision(2)
                  << res.inner_prod_identity_err
                  << std::fixed << std::setprecision(3) << " [" << dt << "s]\n";
    }

    std::cout << "\n=== TEST 2: Adversarial Sparse / Structured Low-Ratio Stress Test ===\n";
    std::vector<SparseResult> sparse_results;
    double max_sparse_err = 0.0;
    auto push_sparse = [&](const SparseResult& s) {
        max_sparse_err = std::max(max_sparse_err, s.inner_prod_err);
        sparse_results.push_back(s);
        std::cout << std::setw(28) << s.label
                  << " (t=" << s.t << ",r=" << s.r << ",|A|=" << s.alphabet_size << ")"
                  << std::fixed << std::setprecision(6)
                  << " E_p=" << s.energy_p
                  << " E_pp=" << s.energy_pp
                  << " sf=" << s.shortfall_p
                  << " d1=" << s.delta_1
                  << " d2=" << s.delta_2
                  << " id_err=" << std::scientific << std::setprecision(1) << s.inner_prod_err
                  << "\n";
    };
    push_sparse(eval_alphabet("stride18_188_6", 188, 6, generate_periodic_subset(188, 6, 18, 20000)));
    push_sparse(eval_alphabet("stride6_188_6_5000", 188, 6, generate_periodic_subset(188, 6, 6, 5000)));
    push_sparse(eval_alphabet("stride18_156_6", 156, 6, generate_periodic_subset(156, 6, 18, 20000)));
    push_sparse(eval_alphabet("stride6_156_6_5000", 156, 6, generate_periodic_subset(156, 6, 6, 5000)));
    push_sparse(eval_alphabet("rand_188_6_N200", 188, 6, generate_random_subset(188, 6, 200, 42)));
    push_sparse(eval_alphabet("rand_188_6_N729", 188, 6, generate_random_subset(188, 6, 729, 43)));
    push_sparse(eval_alphabet("rand_188_6_N5000", 188, 6, generate_random_subset(188, 6, 5000, 44)));
    push_sparse(eval_alphabet("rand_156_6_N729", 156, 6, generate_random_subset(156, 6, 729, 45)));

    // Also test a pure periodic collapse where 2^18 == 1 mod 27: stride 18 has only 11 positions,
    // all code(w) mod 27 are congruent to sum 3^j mod 27!
    // And a super-low-ratio block where alphabet is concentrated on a single mod-3^r class:
    {
        std::vector<std::vector<uint8_t>> collapsed;
        // Take pairs of stride-18 blocks: t=188, r=6, stride=54? Only 4 positions for 188.
        // Instead use stride=30 for t=188 (7 positions -> C(7,6)=7 words), where 2^30 mod 9 = 1!
        collapsed = generate_periodic_subset(188, 6, 30, 100);
        push_sparse(eval_alphabet("stride30_188_6", 188, 6, collapsed));
        // Dense adversarial cluster: all 6 ones placed at positions >= 180 (last 8 positions, C(8,6)=28)
        std::vector<std::vector<uint8_t>> tail;
        std::vector<int> pos = {180, 181, 182, 183, 184, 185, 186, 187};
        for (int a = 0; a < 8; ++a)
            for (int b = a + 1; b < 8; ++b) {
                std::vector<uint8_t> w(188, 0);
                for (int i = 0; i < 8; ++i)
                    if (i != a && i != b) w[pos[i]] = 1;
                tail.push_back(std::move(w));
            }
        push_sparse(eval_alphabet("tail8_188_6", 188, 6, tail));
    }

    std::cout << "\n=== TEST 3: 10^8 Real Odd-Integer Collatz Trajectory Slice Audit ===\n";
    const uint64_t N_ODD = 100000000ULL;
    unsigned nt = std::max(1u, std::thread::hardware_concurrency());
    // Track 4 slices: (16,4), (24,6), (48,6), (156,6), (188,6)
    struct SliceCfg { int t, r; uint64_t M1, M2; };
    std::vector<SliceCfg> scfgs = {
        {16, 4, pow3_u64(4), pow3_u64(8)},
        {24, 6, pow3_u64(6), pow3_u64(12)},
        {48, 6, pow3_u64(6), pow3_u64(12)},
        {156, 6, pow3_u64(6), pow3_u64(12)},
        {188, 6, pow3_u64(6), pow3_u64(12)}
    };
    std::vector<std::vector<uint64_t>> g_hist(scfgs.size());
    std::vector<uint64_t> g_cnt(scfgs.size(), 0);
    for (size_t i = 0; i < scfgs.size(); ++i) g_hist[i].assign(scfgs[i].M2, 0);

    std::atomic<uint64_t> g_overflow{0};
    auto t3_0 = std::chrono::steady_clock::now();

    std::vector<std::vector<std::vector<uint64_t>>> t_hist(nt);
    std::vector<std::vector<uint64_t>> t_cnt(nt, std::vector<uint64_t>(scfgs.size(), 0));
    for (unsigned tid = 0; tid < nt; ++tid) {
        t_hist[tid].resize(scfgs.size());
        for (size_t i = 0; i < scfgs.size(); ++i) t_hist[tid][i].assign(scfgs[i].M2, 0);
    }

    std::vector<std::thread> pool;
    for (unsigned tid = 0; tid < nt; ++tid) {
        pool.emplace_back([&, tid]() {
            uint64_t i0 = (N_ODD * tid) / nt;
            uint64_t i1 = (N_ODD * (tid + 1)) / nt;
            std::array<uint64_t, 5> code_acc;
            std::array<uint64_t, 5> p3_acc;
            std::array<int, 5> ones_acc;
            const std::array<uint64_t, 5> M2s = {
                scfgs[0].M2, scfgs[1].M2, scfgs[2].M2, scfgs[3].M2, scfgs[4].M2
            };
            uint64_t local_ovf = 0;

            for (uint64_t idx = i0; idx < i1; ++idx) {
                __uint128_t x = static_cast<__uint128_t>(2 * idx + 1);
                code_acc.fill(0);
                p3_acc.fill(1);
                ones_acc.fill(0);

                // Run 188 shortcut steps
                for (int step = 0; step < 188; ++step) {
                    uint8_t b = static_cast<uint8_t>(x & 1);
                    if (b) {
                        if (x > ((__uint128_t)1 << 125)) { local_ovf++; break; }
                        x = (3 * x + 1) >> 1;
                    } else {
                        x >>= 1;
                    }
                    // Update accumulators for slices with step < t
                    for (int s = 0; s < 5; ++s) {
                        if (step < scfgs[s].t) {
                            uint64_t M2 = M2s[s];
                            uint64_t c = code_acc[s] + code_acc[s];
                            if (c >= M2) c -= M2;
                            if (b) {
                                c += p3_acc[s];
                                if (c >= M2) c -= M2;
                                p3_acc[s] = (p3_acc[s] * 3) % M2;
                                ones_acc[s]++;
                            }
                            code_acc[s] = c;
                        }
                    }
                    // Record when step+1 hits target t
                    if (step == 15 && ones_acc[0] == scfgs[0].r) {
                        t_hist[tid][0][code_acc[0]]++;
                        t_cnt[tid][0]++;
                    } else if (step == 23 && ones_acc[1] == scfgs[1].r) {
                        t_hist[tid][1][code_acc[1]]++;
                        t_cnt[tid][1]++;
                    } else if (step == 47 && ones_acc[2] == scfgs[2].r) {
                        t_hist[tid][2][code_acc[2]]++;
                        t_cnt[tid][2]++;
                    } else if (step == 155 && ones_acc[3] == scfgs[3].r) {
                        t_hist[tid][3][code_acc[3]]++;
                        t_cnt[tid][3]++;
                    } else if (step == 187 && ones_acc[4] == scfgs[4].r) {
                        t_hist[tid][4][code_acc[4]]++;
                        t_cnt[tid][4]++;
                    }
                }
            }
            if (local_ovf) g_overflow.fetch_add(local_ovf);
        });
    }
    for (auto& th : pool) th.join();

    for (unsigned tid = 0; tid < nt; ++tid) {
        for (size_t s = 0; s < scfgs.size(); ++s) {
            g_cnt[s] += t_cnt[tid][s];
            for (uint64_t c = 0; c < scfgs[s].M2; ++c) g_hist[s][c] += t_hist[tid][s][c];
        }
    }
    auto t3_1 = std::chrono::steady_clock::now();
    double emp_sec = std::chrono::duration<double>(t3_1 - t3_0).count();

    std::ostringstream emp_json;
    emp_json << std::setprecision(10);
    for (size_t s = 0; s < scfgs.size(); ++s) {
        uint64_t M1 = scfgs[s].M1, M2 = scfgs[s].M2;
        uint64_t cnt = g_cnt[s];
        double ep = 0.0, epp = 0.0, sf = 0.0, d1 = 0.0, d2 = 0.0;
        if (cnt > 0) {
            double N = static_cast<double>(cnt);
            std::vector<double> law1(M1, 0.0);
            for (uint64_t q = 0; q < M1; ++q)
                for (uint64_t rmod = 0; rmod < M1; ++rmod)
                    law1[rmod] += static_cast<double>(g_hist[s][q * M1 + rmod]);
            double m2_p = 0.0;
            for (uint64_t x = 0; x < M1; ++x) {
                law1[x] /= N;
                m2_p += law1[x] * law1[x];
            }
            // Also compute synthetic self-join energy mod M2 from empirical distribution
            uint64_t w2t_M2 = pow2_mod(scfgs[s].t, M2);
            std::vector<double> join_law(M2, 0.0);
            for (uint64_t a = 0; a < M2; ++a) {
                if (g_hist[s][a] == 0) continue;
                double la = static_cast<double>(g_hist[s][a]) / N;
                uint64_t wa = static_cast<uint64_t>((__uint128_t)w2t_M2 * a % M2);
                uint64_t sm = wa % M1, qm = wa / M1;
                for (uint64_t b = 0; b < M1; ++b) {
                    if (law1[b] == 0.0) continue;
                    uint64_t jq = qm + b;
                    if (jq >= M1) jq -= M1;
                    join_law[jq * M1 + sm] += la * law1[b];
                }
            }
            double m2_pp = 0.0;
            for (uint64_t z = 0; z < M2; ++z) m2_pp += join_law[z] * join_law[z];
            ep = std::log(static_cast<double>(M1) * m2_p);
            epp = std::log(static_cast<double>(M2) * m2_pp);
            sf = std::max(0.0, scfgs[s].r * std::log(3.0) - std::log(N));
            d1 = ep - sf;
            d2 = 0.5 * (epp - 2.0 * sf);
        }
        std::cout << "EMP (t=" << std::setw(3) << scfgs[s].t << ", r=" << scfgs[s].r
                  << ") hits=" << std::setw(10) << cnt
                  << std::fixed << std::setprecision(6)
                  << " E_p=" << ep << " E_pp=" << epp
                  << " sf=" << sf << " d1=" << d1 << " d2=" << d2 << "\n";
        if (s > 0) emp_json << ",\n";
        emp_json << "    {"
                 << "\"t\": " << scfgs[s].t
                 << ", \"r\": " << scfgs[s].r
                 << ", \"hits\": " << cnt
                 << ", \"energy_p\": " << ep
                 << ", \"energy_pp\": " << epp
                 << ", \"shortfall_p\": " << sf
                 << ", \"delta_1\": " << d1
                 << ", \"delta_2\": " << d2
                 << "}";
    }

    auto t1 = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t1 - t0).count();
    bool id_ok = (max_dp_err < 1e-11 && max_sparse_err < 1e-11 && g_overflow.load() == 0);

    std::string out_path = "scripts/route_b_collision_probe_results.json";
    std::ofstream out(out_path);
    out << std::setprecision(12);
    out << "{\n"
        << "  \"experiment\": \"route_b_collision_probe\",\n"
        << "  \"odd_samples\": " << N_ODD << ",\n"
        << "  \"threads\": " << nt << ",\n"
        << "  \"emp_elapsed_s\": " << emp_sec << ",\n"
        << "  \"total_elapsed_s\": " << total_sec << ",\n"
        << "  \"overflow_count\": " << g_overflow.load() << ",\n"
        << "  \"max_dp_identity_err\": " << max_dp_err << ",\n"
        << "  \"max_sparse_identity_err\": " << max_sparse_err << ",\n"
        << "  \"verified\": " << (id_ok ? "true" : "false") << ",\n"
        << "  \"exact_dp\": [\n";
    for (size_t i = 0; i < dp_results.size(); ++i) {
        const auto& r = dp_results[i];
        if (i > 0) out << ",\n";
        out << "    {"
            << "\"t\": " << r.t << ", \"r\": " << r.r
            << ", \"is_regular\": " << (r.is_regular ? "true" : "false")
            << ", \"size\": " << r.size
            << ", \"energy_p\": " << r.energy_p
            << ", \"shortfall_p\": " << r.shortfall_p
            << ", \"energy_pp\": " << r.energy_pp
            << ", \"inner_prod\": " << r.inner_prod_exact
            << ", \"id_err\": " << r.inner_prod_identity_err
            << ", \"drop2_lower\": " << r.drop2_lower
            << ", \"delta_1\": " << r.delta_1
            << ", \"delta_2\": " << r.delta_2
            << "}";
    }
    out << "\n  ],\n  \"adversarial_sparse\": [\n";
    for (size_t i = 0; i < sparse_results.size(); ++i) {
        const auto& s = sparse_results[i];
        if (i > 0) out << ",\n";
        out << "    {"
            << "\"label\": \"" << s.label << "\""
            << ", \"t\": " << s.t << ", \"r\": " << s.r
            << ", \"alphabet_size\": " << s.alphabet_size
            << ", \"energy_p\": " << s.energy_p
            << ", \"shortfall_p\": " << s.shortfall_p
            << ", \"energy_pp\": " << s.energy_pp
            << ", \"delta_1\": " << s.delta_1
            << ", \"delta_2\": " << s.delta_2
            << ", \"id_err\": " << s.inner_prod_err
            << "}";
    }
    out << "\n  ],\n  \"empirical_1e8_odd\": [\n"
        << emp_json.str() << "\n  ]\n}\n";
    out.close();

    std::cout << "DONE max_dp_err=" << std::scientific << max_dp_err
              << " max_sparse_err=" << max_sparse_err
              << " overflow=" << g_overflow.load()
              << " total_s=" << std::fixed << std::setprecision(3) << total_sec
              << " verified=" << (id_ok ? "true" : "false")
              << " out=" << out_path << "\n";
    return id_ok ? 0 : 1;
}
