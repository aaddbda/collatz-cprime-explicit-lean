#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <thread>
#include <vector>

namespace {

inline uint64_t ceil_pos_u64(long double x) {
    long double m = x > 0.0L ? x : 0.0L;
    return static_cast<uint64_t>(std::ceil(m)) + 1ULL;
}

inline long double block_ceiling_ld(int B) {
    static const long double kLog3 = std::log(3.0L);
    static const long double kLog2 = std::log(2.0L);
    return static_cast<long double>(B) * kLog3 + static_cast<long double>(B + 1) * kLog2;
}

inline uint64_t apply_F(uint64_t n, int fkind) {
    switch (fkind) {
        case 0: return n + 1ULL;
        case 1: return n + 5ULL;
        case 2: return (n < 500000ULL) ? (2ULL * n + 1ULL) : (n + 10ULL);
        default: return n + (n % 7ULL) + 1ULL;
    }
}

inline long double eval_seq(uint64_t n, long double M0, int skind, long double param) {
    long double nd = static_cast<long double>(n);
    switch (skind) {
        case 0: return M0 / (nd + 1.0L);
        case 1: {
            long double base = std::min(M0, 0.5L);
            return base + (M0 - base) / (nd + 2.0L);
        }
        case 2: return M0 * std::pow(param, nd);
        default: {
            uint64_t step = static_cast<uint64_t>(std::max<long double>(1.0L, param));
            uint64_t bucket = n / step;
            return M0 / static_cast<long double>(bucket + 1ULL);
        }
    }
}

struct Suite1Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    uint64_t overflows = 0;
    uint64_t max_k_used = 0;
};

struct Suite2Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    uint64_t low_branch = 0;
    uint64_t plateau_branch = 0;
    uint64_t overflows = 0;
};

struct Suite3Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    uint64_t plateau_hits = 0;
    uint64_t overflows = 0;
};

void run_suite1(uint64_t count, uint64_t seed, Suite1Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> distM(0.5, 20.0);
    std::uniform_real_distribution<double> distE(0.05, 1.0);
    std::uniform_real_distribution<double> distR(0.5, 0.995);
    std::uniform_int_distribution<int> distKind(0, 3);
    for (uint64_t i = 0; i < count; ++i) {
        long double M0 = static_cast<long double>(distM(rng));
        long double eps = static_cast<long double>(distE(rng));
        int fkind = distKind(rng);
        int skind = distKind(rng);
        long double param = (skind == 2)
            ? static_cast<long double>(distR(rng))
            : static_cast<long double>(1 + (rng() % 20));
        uint64_t K = ceil_pos_u64(M0 / eps);
        if (K > 5000ULL) {
            ++out.overflows;
            continue;
        }
        uint64_t nk = 0ULL;
        bool found = false;
        for (uint64_t k = 0; k < K; ++k) {
            uint64_t fnk = apply_F(nk, fkind);
            long double d_nk = eval_seq(nk, M0, skind, param);
            long double d_fnk = eval_seq(fnk, M0, skind, param);
            if (!std::isfinite(d_nk) || !std::isfinite(d_fnk)) {
                ++out.overflows;
                found = true;
                break;
            }
            if (d_nk - d_fnk < eps + 1e-12L * std::max(1.0L, M0)) {
                if (k > out.max_k_used) out.max_k_used = k;
                found = true;
                break;
            }
            nk = std::max(nk, fnk);
        }
        if (!found) ++out.viol;
    }
    out.samples = count;
}

void run_suite2(uint64_t count, uint64_t seed, Suite2Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<int> distB(1, 6);
    std::uniform_real_distribution<double> distE(0.08, 1.2);
    std::uniform_int_distribution<int> distF(0, 1);
    std::uniform_int_distribution<int> distN(1, 64);
    long double seq[256];
    uint64_t ns[256];
    for (uint64_t i = 0; i < count; ++i) {
        int B = distB(rng);
        long double M0 = block_ceiling_ld(B);
        long double eps = static_cast<long double>(distE(rng));
        uint64_t K = ceil_pos_u64(M0 / eps);
        int fkind = distF(rng); // +1 or +5 keeps step horizon compact
        uint64_t nk = 0ULL;
        if (K >= 250ULL) {
            ++out.overflows;
            continue;
        }
        // Build metastable nodes up to F(n_{K-1})
        uint64_t max_idx = 0ULL;
        for (uint64_t k = 0; k < K; ++k) {
            ns[k] = nk;
            uint64_t fnk = apply_F(nk, fkind);
            if (fnk > max_idx) max_idx = fnk;
            nk = std::max(nk, fnk);
        }
        if (max_idx >= 255ULL) {
            // Fall back to fkind = 0 (n+1) bounded horizon
            nk = 0ULL; max_idx = 0ULL; fkind = 0;
            for (uint64_t k = 0; k < K; ++k) {
                ns[k] = nk;
                uint64_t fnk = apply_F(nk, fkind);
                if (fnk > max_idx) max_idx = fnk;
                nk = std::max(nk, fnk);
            }
        }
        long double cur = M0;
        seq[0] = cur;
        uint64_t N_base = static_cast<uint64_t>(distN(rng));
        for (uint64_t t = 0; t < max_idx; ++t) {
            uint64_t Nt = (cur > 0.0L)
                ? (N_base + ((rng() & 3ULL) * (t + 1ULL)))
                : 1ULL;
            long double next = (cur > 0.0L)
                ? std::max(0.0L, cur - 1.0L / static_cast<long double>(Nt))
                : 0.0L;
            if (next < 0.0L || next > cur + 1e-15L || next > M0 + 1e-15L) ++out.viol;
            cur = next;
            seq[t + 1] = cur;
        }
        bool found = false;
        for (uint64_t k = 0; k < K; ++k) {
            uint64_t n = ns[k];
            uint64_t fn = apply_F(n, fkind);
            long double dn = seq[n];
            if (dn <= eps + 1e-12L) {
                ++out.low_branch;
                found = true;
                break;
            }
            if (dn - seq[fn] < eps + 1e-12L) {
                // Verify 1/eps < N_n when n+1 <= fn and seq[n+1] > 0
                if (n + 1ULL <= fn && seq[n + 1ULL] > 0.0L) {
                    long double invN = dn - seq[n + 1ULL];
                    if (invN > eps + 1e-12L) ++out.viol;
                }
                ++out.plateau_branch;
                found = true;
                break;
            }
        }
        if (!found) ++out.viol;
    }
    out.samples = count;
}

void run_suite3(uint64_t count, uint64_t seed, Suite3Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> distM(0.8, 3.0);
    std::uniform_real_distribution<double> distE(0.05, 0.45);
    long double seq[256];
    for (uint64_t i = 0; i < count; ++i) {
        long double M0 = static_cast<long double>(distM(rng));
        long double eps = static_cast<long double>(distE(rng));
        uint64_t K = ceil_pos_u64(M0 / eps);
        if (K >= 200ULL) {
            ++out.overflows;
            continue;
        }
        long double step_len = static_cast<long double>(1 + (rng() % 3));
        uint64_t max_idx = K * static_cast<uint64_t>(step_len) + 1ULL;
        if (max_idx >= 255ULL) {
            step_len = 1.0L;
            max_idx = K + 1ULL;
        }
        uint64_t fstep = static_cast<uint64_t>(step_len);
        long double cur = M0;
        seq[0] = cur;
        for (uint64_t t = 0; t < max_idx; ++t) {
            long double gap = cur - 0.5L;
            if (gap <= 1e-15L) {
                ++out.viol;
                break;
            }
            uint64_t Nt = static_cast<uint64_t>(std::ceil(20.0L / gap)) + 2ULL;
            long double next = std::max(0.0L, cur - 1.0L / static_cast<long double>(Nt));
            if (next <= 0.5L) ++out.viol;
            cur = next;
            seq[t + 1] = cur;
        }
        bool found = false;
        for (uint64_t k = 0; k < K; ++k) {
            uint64_t n = k * fstep;
            uint64_t fn = n + fstep;
            if (seq[n] > eps && seq[n] - seq[fn] < eps + 1e-12L) {
                ++out.plateau_hits;
                found = true;
                break;
            }
        }
        if (!found) ++out.viol;
    }
    out.samples = count;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const unsigned nthreads = std::min(16u, std::max(4u, std::thread::hardware_concurrency()));
    const uint64_t N1 = 40000000ULL;
    const uint64_t N2 = 30000000ULL;
    const uint64_t N3 = 30000000ULL;

    std::vector<Suite1Stats> s1(nthreads);
    std::vector<Suite2Stats> s2(nthreads);
    std::vector<Suite3Stats> s3(nthreads);
    std::vector<std::thread> threads;
    threads.reserve(nthreads);
    for (unsigned t = 0; t < nthreads; ++t) {
        uint64_t c1 = N1 / nthreads + (t < N1 % nthreads ? 1 : 0);
        uint64_t c2 = N2 / nthreads + (t < N2 % nthreads ? 1 : 0);
        uint64_t c3 = N3 / nthreads + (t < N3 % nthreads ? 1 : 0);
        threads.emplace_back([&, t, c1, c2, c3]() {
            run_suite1(c1, 0xB501000000ULL + t * 1009ULL, s1[t]);
            run_suite2(c2, 0xB502000000ULL + t * 1009ULL, s2[t]);
            run_suite3(c3, 0xB503000000ULL + t * 1009ULL, s3[t]);
        });
    }
    for (auto& th : threads) th.join();

    Suite1Stats r1; Suite2Stats r2; Suite3Stats r3;
    for (unsigned t = 0; t < nthreads; ++t) {
        r1.samples += s1[t].samples; r1.viol += s1[t].viol;
        r1.overflows += s1[t].overflows;
        r1.max_k_used = std::max(r1.max_k_used, s1[t].max_k_used);
        r2.samples += s2[t].samples; r2.viol += s2[t].viol;
        r2.low_branch += s2[t].low_branch;
        r2.plateau_branch += s2[t].plateau_branch;
        r2.overflows += s2[t].overflows;
        r3.samples += s3[t].samples; r3.viol += s3[t].viol;
        r3.plateau_hits += s3[t].plateau_hits;
        r3.overflows += s3[t].overflows;
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    uint64_t total = r1.samples + r2.samples + r3.samples;
    uint64_t total_ovf = r1.overflows + r2.overflows + r3.overflows;
    bool verified = (total == 100000000ULL) && (total_ovf == 0) &&
                    (r1.viol == 0) && (r2.viol == 0) && (r3.viol == 0);

    std::cout << std::fixed << std::setprecision(3)
              << "route_b5_metastability_verify: total=" << total
              << " threads=" << nthreads
              << " elapsed=" << elapsed << "s"
              << " verified=" << (verified ? "true" : "false") << "\n"
              << "  suite1(antitone_metastability): n=" << r1.samples
              << " max_k=" << r1.max_k_used << " viol=" << r1.viol
              << " ovf=" << r1.overflows << "\n"
              << "  suite2(iterRate_dichotomy): n=" << r2.samples
              << " low=" << r2.low_branch << " plateau=" << r2.plateau_branch
              << " viol=" << r2.viol << " ovf=" << r2.overflows << "\n"
              << "  suite3(barrierF_plateau): n=" << r3.samples
              << " plateau_hits=" << r3.plateau_hits
              << " viol=" << r3.viol << " ovf=" << r3.overflows << "\n";

    std::ofstream jf("/home/canary/antigravity/scripts/route_b5_metastability_verify_results.json");
    jf << "{\n"
       << "  \"script\": \"scripts/route_b5_metastability_verify.cpp\",\n"
       << "  \"threads\": " << nthreads << ",\n"
       << "  \"total_samples\": " << total << ",\n"
       << "  \"elapsed_sec\": " << std::fixed << std::setprecision(3) << elapsed << ",\n"
       << "  \"overflows\": " << total_ovf << ",\n"
       << "  \"suite1_samples\": " << r1.samples << ",\n"
       << "  \"suite1_max_k_used\": " << r1.max_k_used << ",\n"
       << "  \"suite1_viol\": " << r1.viol << ",\n"
       << "  \"suite2_samples\": " << r2.samples << ",\n"
       << "  \"suite2_low_branch\": " << r2.low_branch << ",\n"
       << "  \"suite2_plateau_branch\": " << r2.plateau_branch << ",\n"
       << "  \"suite2_viol\": " << r2.viol << ",\n"
       << "  \"suite3_samples\": " << r3.samples << ",\n"
       << "  \"suite3_plateau_hits\": " << r3.plateau_hits << ",\n"
       << "  \"suite3_viol\": " << r3.viol << ",\n"
       << "  \"verified\": " << (verified ? "true" : "false") << "\n"
       << "}\n";
    return verified ? 0 : 1;
}
