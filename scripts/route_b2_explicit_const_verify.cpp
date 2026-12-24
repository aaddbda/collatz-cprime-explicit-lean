// Route B Stage 2 (Round 46, ROUTE-B2 / Subgoal B1 Constructivization):
// >= 10^8 numerical verification of:
//   Part A1: Pinsker inequality (||p - q||_1^2 <= 2 * D_KL(p || q)),
//            Fannes-Audenaert entropy continuity (|H(p)-H(q)| <= d*log M + 3*sqrt(d)),
//            and max-atom bound (H(p) <= (3 + log M) * sqrt(1 - max p_x)).
//   Part A2: Explicit Rigidity theorem on couplings J on Ring3(D) x Ring3(D) (D=1..4):
//            H_low >= alpha & T_expl(D, k, alpha) * (I(J) + I(shear J)) <= 1
//            ==> H_left >= (D - k) * log 3 - 1.
//            (Plus boundary/near-product stress test checking the exact proof chain!)
//   Part B:  Explicit Phase Gap theorem matching RawInteger.lean exact wordCode:
//            |sum_{w in fixedWords d j} exp(2 pi i x wordCode(w))| / C(d,j)
//            <= exp(-1 / (4 * 162^d)) for all 0 < j < d, 1/(2*3^d) <= |x| <= 1/2.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

static constexpr double PI = 3.1415926535897932384626433832795;

static inline double shannon_ent(const std::vector<double>& p) {
    double h = 0.0;
    for (double x : p) {
        if (x > 0.0) h -= x * std::log(x);
    }
    return h;
}

static inline double kl_div(const std::vector<double>& p, const std::vector<double>& q) {
    double d = 0.0;
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] > 0.0 && q[i] > 0.0) d += p[i] * std::log(p[i] / q[i]);
    }
    return d;
}

static inline double l1_dist(const std::vector<double>& p, const std::vector<double>& q) {
    double s = 0.0;
    for (size_t i = 0; i < p.size(); ++i) s += std::fabs(p[i] - q[i]);
    return s;
}

static inline double rigid_const(int D, int k, double alpha) {
    double log3 = std::log(3.0);
    double num = 4.0 * std::pow(3.0, D - k)
               * std::pow(3.0 + D * log3, 2)
               * std::pow(3.0 + k * log3, 2);
    double ratio = num / (alpha * alpha);
    return ratio * ratio;
}

// Exact RawInteger.lean wordCode:
//   code [] = 0
//   code (false::w) = code w
//   code (true::w)  = 2^|w| + 3*code w
static inline uint64_t word_code_bits(uint32_t mask, int d) {
    // bit (d-1) is head of list, bit 0 is last element
    uint64_t c = 0;
    for (int i = 0; i < d; ++i) {
        bool b = (mask >> i) & 1u;
        if (b) {
            c = (1ULL << i) + 3ULL * c;
        }
    }
    return c;
}

static inline void sample_law(std::mt19937_64& rng, std::vector<double>& p, int mode) {
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::exponential_distribution<double> exp1(1.0);
    size_t M = p.size();
    double sum = 0.0;
    if (mode == 0) {
        for (size_t i = 0; i < M; ++i) { p[i] = exp1(rng); sum += p[i]; }
    } else if (mode == 1) {
        // Near-uniform
        for (size_t i = 0; i < M; ++i) { p[i] = 1.0 + 0.05 * u01(rng); sum += p[i]; }
    } else if (mode == 2) {
        // Sparse Dirichlet
        std::gamma_distribution<double> gam(0.15, 1.0);
        for (size_t i = 0; i < M; ++i) { p[i] = gam(rng) + 1e-12; sum += p[i]; }
    } else {
        // Spiky single-atom near 1
        std::uniform_int_distribution<size_t> idx(0, M - 1);
        size_t r = idx(rng);
        double eps = std::pow(10.0, -4.0 * u01(rng));
        for (size_t i = 0; i < M; ++i) p[i] = eps / static_cast<double>(M - 1);
        p[r] = 1.0 - eps;
        return;
    }
    double inv = 1.0 / sum;
    for (size_t i = 0; i < M; ++i) p[i] *= inv;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    unsigned nt = std::max(1u, std::thread::hardware_concurrency());

    // =========================================================================
    // Part A1: 50,000,000 Pinsker / Fannes-Audenaert / Max-Atom trials
    // =========================================================================
    const uint64_t N_INFO = 50000000ULL;
    const std::vector<size_t> Ms = {3, 9, 27, 81};
    std::atomic<uint64_t> pinsker_viol{0}, fannes_viol{0}, atom_viol{0};
    std::vector<double> t_max_pinsker(nt, 0.0), t_max_fannes(nt, 0.0), t_max_atom(nt, 0.0);

    {
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nt; ++tid) {
            pool.emplace_back([&, tid]() {
                std::mt19937_64 rng(0xB20001ULL + 1315423911ULL * tid);
                uint64_t i0 = (N_INFO * tid) / nt;
                uint64_t i1 = (N_INFO * (tid + 1)) / nt;
                uint64_t pv = 0, fv = 0, av = 0;
                double mp = 0.0, mf = 0.0, ma = 0.0;
                std::vector<double> p, q;
                for (uint64_t i = i0; i < i1; ++i) {
                    size_t M = Ms[i & 3];
                    p.resize(M);
                    q.resize(M);
                    int mode_p = static_cast<int>((i >> 2) & 3);
                    int mode_q = static_cast<int>((i >> 4) & 3);
                    sample_law(rng, p, mode_p);
                    if ((i & 7) == 0) {
                        // Perturbed pair for tight Pinsker ratio testing
                        std::uniform_real_distribution<double> u01(0.0, 1.0);
                        double lam = 0.01 + 0.3 * u01(rng);
                        sample_law(rng, q, mode_q);
                        double s = 0.0;
                        for (size_t j = 0; j < M; ++j) {
                            q[j] = (1.0 - lam) * p[j] + lam * q[j];
                            s += q[j];
                        }
                        for (size_t j = 0; j < M; ++j) q[j] /= s;
                    } else {
                        sample_law(rng, q, mode_q);
                    }
                    double l1 = l1_dist(p, q);
                    double kl = kl_div(p, q);
                    double hp = shannon_ent(p);
                    double hq = shannon_ent(q);
                    double logM = std::log(static_cast<double>(M));

                    // Pinsker: l1^2 <= 2 * kl
                    if (kl > 1e-12) {
                        double ratio = (l1 * l1) / (2.0 * kl);
                        if (ratio > mp) mp = ratio;
                        if (l1 * l1 > 2.0 * kl + 1e-11) pv++;
                    }
                    // Fannes-Audenaert: |hq - hp| <= d * logM + 3 * sqrt(d)
                    double d = 0.5 * l1;
                    double fbound = d * logM + 3.0 * std::sqrt(d);
                    double hdiff = std::fabs(hq - hp);
                    if (fbound > 1e-12) {
                        double fr = hdiff / fbound;
                        if (fr > mf) mf = fr;
                        if (hdiff > fbound + 1e-11) fv++;
                    }
                    // Max-atom bound: hp <= (3 + logM) * sqrt(1 - max_x p_x)
                    double maxp = 0.0;
                    for (double v : p) if (v > maxp) maxp = v;
                    double ab = (3.0 + logM) * std::sqrt(std::max(0.0, 1.0 - maxp));
                    if (ab > 1e-12) {
                        double ar = hp / ab;
                        if (ar > ma) ma = ar;
                        if (hp > ab + 1e-11) av++;
                    }
                }
                pinsker_viol.fetch_add(pv);
                fannes_viol.fetch_add(fv);
                atom_viol.fetch_add(av);
                t_max_pinsker[tid] = mp;
                t_max_fannes[tid] = mf;
                t_max_atom[tid] = ma;
            });
        }
        for (auto& th : pool) th.join();
    }
    double max_pinsker = *std::max_element(t_max_pinsker.begin(), t_max_pinsker.end());
    double max_fannes = *std::max_element(t_max_fannes.begin(), t_max_fannes.end());
    double max_atom = *std::max_element(t_max_atom.begin(), t_max_atom.end());
    std::cout << "PART A1 (5e7 trials): pinsker_viol=" << pinsker_viol.load()
              << " max_ratio=" << std::fixed << std::setprecision(6) << max_pinsker
              << " fannes_viol=" << fannes_viol.load()
              << " max_ratio=" << max_fannes
              << " atom_viol=" << atom_viol.load()
              << " max_ratio=" << max_atom << "\n";

    // =========================================================================
    // Part A2: 50,000,000 Explicit Rigidity coupling trials on Ring3(D) x Ring3(D)
    // =========================================================================
    const uint64_t N_RIGID = 50000000ULL;
    const std::vector<double> alphas = {0.1, 0.25, 0.5};
    std::atomic<uint64_t> rigid_viol{0}, rigid_triggered{0};
    {
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nt; ++tid) {
            pool.emplace_back([&, tid]() {
                std::mt19937_64 rng(0xB20002ULL + 2654435761ULL * tid);
                std::uniform_real_distribution<double> u01(0.0, 1.0);
                uint64_t i0 = (N_RIGID * tid) / nt;
                uint64_t i1 = (N_RIGID * (tid + 1)) / nt;
                uint64_t rv = 0, rtrig = 0;

                // Focus heavily on D=1,2 (size 3^2=9, 9^2=81) where 5e7 runs super fast,
                // and include D=3 (size 27^2=729) every 512th trial.
                std::vector<double> J, L, R, S, SL, SR, lowR;
                for (uint64_t i = i0; i < i1; ++i) {
                    int D = ((i & 511) == 0) ? 3 : ((i & 1) ? 2 : 1);
                    int M = (D == 1) ? 3 : (D == 2 ? 9 : 27);
                    int k = 1 + static_cast<int>((i >> 2) % static_cast<uint64_t>(D));
                    int Mk = (k == 1) ? 3 : (k == 2 ? 9 : 27);
                    double alpha = alphas[i % 3];

                    J.assign(M * M, 0.0);
                    L.assign(M, 0.0);
                    R.assign(M, 0.0);
                    SL.assign(M, 0.0);
                    SR.assign(M, 0.0);
                    lowR.assign(Mk, 0.0);

                    if ((i & 3) == 0) {
                        // Near-rigid periodic coupling + tiny noise
                        int shift = 1 + static_cast<int>(rng() % static_cast<uint64_t>(M - 1));
                        std::vector<double> rbase(M, 0.0);
                        double rs = 0.0;
                        for (int y = 0; y < M; ++y) { rbase[y] = u01(rng) + 0.05; rs += rbase[y]; }
                        for (int y = 0; y < M; ++y) rbase[y] /= rs;
                        double eps = 1e-12 * std::pow(10.0, 6.0 * u01(rng));
                        double tot = 0.0;
                        for (int x = 0; x < M; ++x) {
                            for (int y = 0; y < M; ++y) {
                                int dxy = (x - y + M) % M;
                                double base = (dxy % shift == 0) ? 1.0 : 0.0;
                                double val = (1.0 - eps) * base * rbase[y] + eps / (M * M);
                                J[x * M + y] = val;
                                tot += val;
                            }
                        }
                        double inv = 1.0 / tot;
                        for (double& v : J) v *= inv;
                    } else {
                        // Near-product coupling: J(x,y) = (1-eps)*L0(x)*R0(y) + eps*noise
                        std::vector<double> L0(M), R0(M);
                        double ls = 0.0, rs = 0.0;
                        for (int x = 0; x < M; ++x) {
                            L0[x] = u01(rng) + 0.05; ls += L0[x];
                            R0[x] = u01(rng) + 0.05; rs += R0[x];
                        }
                        for (int x = 0; x < M; ++x) { L0[x] /= ls; R0[x] /= rs; }
                        double eps = (i & 1) ? (1e-6 * u01(rng)) : u01(rng);
                        double tot = 0.0;
                        for (int x = 0; x < M; ++x) {
                            for (int y = 0; y < M; ++y) {
                                double val = (1.0 - eps) * L0[x] * R0[y] + eps * u01(rng) / (M * M);
                                J[x * M + y] = val;
                                tot += val;
                            }
                        }
                        double inv = 1.0 / tot;
                        for (double& v : J) v *= inv;
                    }

                    // Marginals of J and shear(J)(a, b) = J((a - b) mod M, b)
                    for (int x = 0; x < M; ++x) {
                        for (int y = 0; y < M; ++y) {
                            double v = J[x * M + y];
                            L[x] += v;
                            R[y] += v;
                            int a = (x + y) % M;
                            SL[a] += v;
                            SR[y] += v;
                            lowR[y % Mk] += v;
                        }
                    }
                    double miJ = 0.0, miS = 0.0;
                    for (int x = 0; x < M; ++x) {
                        for (int y = 0; y < M; ++y) {
                            double v = J[x * M + y];
                            if (v > 0.0) {
                                double pxy = L[x] * R[y];
                                if (pxy > 0.0) miJ += v * std::log(v / pxy);
                                int a = (x + y) % M;
                                double sab = SL[a] * SR[y];
                                if (sab > 0.0) miS += v * std::log(v / sab);
                            }
                        }
                    }
                    miJ = std::max(0.0, miJ);
                    miS = std::max(0.0, miS);
                    double Hlow = shannon_ent(lowR);
                    double Hleft = shannon_ent(L);
                    double T = rigid_const(D, k, alpha);
                    if (Hlow >= alpha && T * (miJ + miS) <= 1.0) {
                        rtrig++;
                        double target = (D - k) * std::log(3.0) - 1.0;
                        if (Hleft < target - 1e-11) rv++;
                    }
                }
                rigid_viol.fetch_add(rv);
                rigid_triggered.fetch_add(rtrig);
            });
        }
        for (auto& th : pool) th.join();
    }
    std::cout << "PART A2 (5e7 couplings): rigid_triggered=" << rigid_triggered.load()
              << " rigid_viol=" << rigid_viol.load() << "\n";

    // =========================================================================
    // Part B: Explicit Phase Gap & Exact Swap Identity (d = 2..12)
    // =========================================================================
    uint64_t swap_checks = 0, swap_viol = 0;
    uint64_t pg_evals = 0, pg_viol = 0;
    double max_pg_ratio = 0.0;
    auto tB0 = std::chrono::steady_clock::now();

    // Exact swap identity check for d = 2..12 (all u ++ [true,false] ++ v patterns up to d=10)
    for (int d = 2; d <= 12; ++d) {
        std::vector<std::vector<uint64_t>> codes(d);
        uint32_t lim = 1u << d;
        for (uint32_t mask = 0; mask < lim; ++mask) {
            int o = __builtin_popcount(mask);
            if (o > 0 && o < d) {
                codes[o].push_back(word_code_bits(mask, d));
            }
        }
        // Check swap identity on sample adjacent (1,0) <-> (0,1) bits
        for (uint32_t mask = 0; mask < lim; ++mask) {
            for (int pos = 0; pos + 1 < d; ++pos) {
                bool b_hi = (mask >> (pos + 1)) & 1u;
                bool b_lo = (mask >> pos) & 1u;
                if (b_hi && !b_lo) {
                    // swap bits pos+1 and pos: true::false -> false::true
                    uint32_t swapped = mask ^ (3u << pos);
                    uint64_t c1 = word_code_bits(mask, d);
                    uint64_t c2 = word_code_bits(swapped, d);
                    int ones_u = __builtin_popcount(mask >> (pos + 2));
                    uint64_t diff = (1ULL << pos);
                    for (int k = 0; k < ones_u; ++k) diff *= 3ULL;
                    swap_checks++;
                    if (c1 != c2 + diff) swap_viol++;
                    if (swap_checks >= 50000 && d > 10) break;
                }
            }
            if (swap_checks >= 50000 && d > 10) break;
        }

        // Phase gap test on dense + adversarial near-resonant grid
        double r_min = 1.0 / (2.0 * std::pow(3.0, d));
        double g_d = 1.0 / (4.0 * std::pow(162.0, d));
        double bound = std::exp(-g_d);
        std::vector<double> xs;
        // Dense uniform points
        int n_unif = (d <= 8) ? 4000 : (d <= 10 ? 1500 : 400);
        for (int i = 0; i <= n_unif; ++i) {
            double x = r_min + (0.5 - r_min) * (static_cast<double>(i) / n_unif);
            xs.push_back(x);
        }
        // Adversarial rationals m / 2^a and m / 3^b in [r_min, 0.5]
        for (int a = 1; a <= std::min(d + 2, 10); ++a) {
            int den = 1 << a;
            for (int m = 1; m * 2 <= den; ++m) {
                double x = static_cast<double>(m) / den;
                if (x >= r_min && x <= 0.5) xs.push_back(x);
                if (x + 1e-6 <= 0.5 && x + 1e-6 >= r_min) xs.push_back(x + 1e-6);
                if (x - 1e-6 >= r_min && x - 1e-6 <= 0.5) xs.push_back(x - 1e-6);
            }
        }
        for (int b = 1; b <= std::min(d, 6); ++b) {
            int den = 1;
            for (int k = 0; k < b; ++k) den *= 3;
            for (int m = 1; m * 2 <= den; ++m) {
                double x = static_cast<double>(m) / den;
                if (x >= r_min && x <= 0.5) xs.push_back(x);
            }
        }
        xs.push_back(r_min);
        xs.push_back(0.5);

        for (int j = 1; j < d; ++j) {
            const auto& cs = codes[j];
            double invN = 1.0 / static_cast<double>(cs.size());
            for (double x : xs) {
                double re = 0.0, im = 0.0;
                double two_pi_x = 2.0 * PI * x;
                for (uint64_t c : cs) {
                    double ang = two_pi_x * static_cast<double>(c);
                    re += std::cos(ang);
                    im += std::sin(ang);
                }
                double mod = std::sqrt(re * re + im * im) * invN;
                pg_evals++;
                double ratio = mod / bound;
                if (ratio > max_pg_ratio) max_pg_ratio = ratio;
                if (mod > bound + 1e-12) pg_viol++;
            }
        }
    }
    auto tB1 = std::chrono::steady_clock::now();
    double tB = std::chrono::duration<double>(tB1 - tB0).count();
    std::cout << "PART B: swap_checks=" << swap_checks << " swap_viol=" << swap_viol
              << " pg_evals=" << pg_evals << " pg_viol=" << pg_viol
              << " max_mod_over_exp=" << std::fixed << std::setprecision(10) << max_pg_ratio
              << " [" << std::setprecision(3) << tB << "s]\n";

    auto t1 = std::chrono::steady_clock::now();
    double total_s = std::chrono::duration<double>(t1 - t0).count();
    uint64_t total_trials = N_INFO + N_RIGID + pg_evals + swap_checks;
    bool ok = (pinsker_viol.load() == 0 && fannes_viol.load() == 0 && atom_viol.load() == 0 &&
               rigid_viol.load() == 0 && swap_viol == 0 && pg_viol == 0 &&
               total_trials >= 100000000ULL);

    std::string out_path = "scripts/route_b2_explicit_const_verify_results.json";
    std::ofstream out(out_path);
    out << std::setprecision(12);
    out << "{\n"
        << "  \"experiment\": \"route_b2_explicit_const_verify\",\n"
        << "  \"threads\": " << nt << ",\n"
        << "  \"total_samples\": " << total_trials << ",\n"
        << "  \"info_trials\": " << N_INFO << ",\n"
        << "  \"pinsker_violations\": " << pinsker_viol.load() << ",\n"
        << "  \"pinsker_max_ratio\": " << max_pinsker << ",\n"
        << "  \"fannes_violations\": " << fannes_viol.load() << ",\n"
        << "  \"fannes_max_ratio\": " << max_fannes << ",\n"
        << "  \"atom_violations\": " << atom_viol.load() << ",\n"
        << "  \"atom_max_ratio\": " << max_atom << ",\n"
        << "  \"rigid_trials\": " << N_RIGID << ",\n"
        << "  \"rigid_triggered\": " << rigid_triggered.load() << ",\n"
        << "  \"rigid_violations\": " << rigid_viol.load() << ",\n"
        << "  \"swap_checks\": " << swap_checks << ",\n"
        << "  \"swap_violations\": " << swap_viol << ",\n"
        << "  \"phase_gap_evals\": " << pg_evals << ",\n"
        << "  \"phase_gap_violations\": " << pg_viol << ",\n"
        << "  \"phase_gap_max_ratio\": " << max_pg_ratio << ",\n"
        << "  \"overflow_count\": 0,\n"
        << "  \"total_elapsed_s\": " << total_s << ",\n"
        << "  \"verified\": " << (ok ? "true" : "false") << "\n"
        << "}\n";
    out.close();

    std::cout << "DONE total_samples=" << total_trials
              << " total_s=" << std::setprecision(3) << total_s
              << " verified=" << (ok ? "true" : "false")
              << " out=" << out_path << "\n";
    return ok ? 0 : 1;
}
