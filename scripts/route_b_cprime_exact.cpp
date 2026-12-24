// Experiment 1 (Route B / Subgoal B1):
// Exact pruned inverse tree leaf counts N_k(a) for all unit classes a mod 3^{k+1} (3 ∤ a).
// Recurrence (Applegate-Lagarias / singletaps CPrimeOriginal.lean):
//   L_0(a) = 1 for a in {1, 2} (mod 3)
//   L_{k+1}(a) = L_k(2a mod 3^{k+1})
//              + [a mod 9 in {2, 8}] * L_k(((2a - 1) / 3) mod 3^{k+1})
//
// Compact unit-class indexing (bijection between {0..3^{k+1}-1 : 3 ∤ a} and {0..2*3^k-1}):
//   idx(a) = 2 * (a / 3) + (a % 3 == 2 ? 1 : 0)
//   inv(idx) = 3 * (idx / 2) + (idx % 2 == 0 ? 1 : 2)
//
// Note: use uint16_t with explicit overflow guard (< 65535) so k=18 fits comfortably in ~3.1 GB
// (two buffers of 2 * 3^18 * 2 bytes = ~1.55 GB each). If any value hits >= 65000, we abort cleanly.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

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

static inline uint64_t unit_idx(uint64_t a) {
    return (a / 3) * 2 + (a % 3 == 2 ? 1 : 0);
}

int main(int argc, char** argv) {
    int max_k = 17;
    if (argc >= 2) {
        max_k = std::atoi(argv[1]);
    }
    if (max_k < 10 || max_k > 18) {
        std::cerr << "max_k must be in [10, 18]\n";
        return 1;
    }
    unsigned num_threads = std::max(1u, std::thread::hardware_concurrency());
    auto t_start = std::chrono::steady_clock::now();

    std::vector<uint16_t> cur(2, 1);  // k=0: a=1 (idx 0), a=2 (idx 1)
    uint64_t mod_prev = 3;
    uint64_t units_prev = 2;

    std::ostringstream json_rows;
    json_rows << std::setprecision(12);

    bool all_verified = true;
    bool k10_anchor_ok = false;
    uint64_t total_classes_processed = 0;
    double global_min_c = std::numeric_limits<double>::infinity();
    double global_max_C = 0.0;
    int argmin_k = -1, argmax_k = -1;
    uint64_t global_argmin_val = 0, global_argmax_val = 0;

    __uint128_t pow4 = 1;
    double pow43 = 1.0;

    auto record_row = [&](int k, uint64_t units, __uint128_t sum_val,
                          uint64_t nmin, uint64_t nmax,
                          uint64_t amin, uint64_t amax, double sec) {
        __uint128_t expected = static_cast<__uint128_t>(2) * pow4;
        bool sum_ok = (sum_val == expected);
        bool strict_ok = (k == 0) ? (nmin == nmax) : (nmin < nmax);
        if (!sum_ok || !strict_ok) all_verified = false;
        if (k == 10) {
            k10_anchor_ok = (nmin == 9 && nmax == 32 && sum_ok && units == 118098);
            if (!k10_anchor_ok) {
                std::cerr << "FATAL: k=10 anchor mismatch! min=" << nmin
                          << " max=" << nmax << " sum=" << u128_to_str(sum_val)
                          << " units=" << units << "\n";
                all_verified = false;
            }
        }
        double ck = static_cast<double>(nmin) / pow43;
        double Ck = static_cast<double>(nmax) / pow43;
        if (ck < global_min_c) {
            global_min_c = ck;
            argmin_k = k;
            global_argmin_val = nmin;
        }
        if (Ck > global_max_C) {
            global_max_C = Ck;
            argmax_k = k;
            global_argmax_val = nmax;
        }
        total_classes_processed += units;

        if (k > 0) json_rows << ",\n";
        json_rows << "    {"
                  << "\"k\": " << k
                  << ", \"unit_classes\": " << units
                  << ", \"sum_exact\": \"" << u128_to_str(sum_val) << "\""
                  << ", \"sum_matches_2_4k\": " << (sum_ok ? "true" : "false")
                  << ", \"N_min\": " << nmin
                  << ", \"N_max\": " << nmax
                  << ", \"strict_sep\": " << (strict_ok ? "true" : "false")
                  << ", \"argmin_a\": " << amin
                  << ", \"argmax_a\": " << amax
                  << ", \"c_k\": " << ck
                  << ", \"C_k\": " << Ck
                  << ", \"elapsed_s\": " << sec
                  << "}";
        std::cout << "k=" << std::setw(2) << k
                  << " units=" << std::setw(10) << units
                  << " min=" << std::setw(4) << nmin << " (a=" << amin << ")"
                  << " max=" << std::setw(5) << nmax << " (a=" << amax << ")"
                  << " c_k=" << std::fixed << std::setprecision(6) << ck
                  << " C_k=" << Ck
                  << " sum_ok=" << (sum_ok ? "1" : "0")
                  << " t=" << std::setprecision(3) << sec << "s\n";
    };

    record_row(0, 2, 2, 1, 1, 1, 1, 0.0);

    std::vector<uint16_t> nxt;
    for (int k = 1; k <= max_k; ++k) {
        auto tk0 = std::chrono::steady_clock::now();
        uint64_t mod_cur = mod_prev * 3;
        uint64_t units_cur = units_prev * 3;
        pow4 *= 4;
        pow43 *= (4.0 / 3.0);

        nxt.assign(units_cur, 0);

        // Thread-local aggregates.
        unsigned nt = (units_cur < 200000) ? 1u : num_threads;
        std::vector<__uint128_t> t_sum(nt, 0);
        std::vector<uint16_t> t_min(nt, std::numeric_limits<uint16_t>::max());
        std::vector<uint16_t> t_max(nt, 0);
        std::vector<uint64_t> t_amin(nt, 0);
        std::vector<uint64_t> t_amax(nt, 0);
        std::vector<uint8_t> t_ovf(nt, 0);

        uint64_t num_q = mod_cur / 3;  // q in [0, 3^k - 1]
        auto worker = [&](unsigned tid) {
            uint64_t q0 = (num_q * tid) / nt;
            uint64_t q1 = (num_q * (tid + 1)) / nt;
            __uint128_t local_sum = 0;
            uint16_t local_min = std::numeric_limits<uint16_t>::max();
            uint16_t local_max = 0;
            uint64_t local_amin = 0;
            uint64_t local_amax = 0;
            uint8_t local_ovf = 0;

            uint64_t mod_p = mod_prev;
            // Maintain idx_even = unit_idx((2a) % mod_p) incrementally.
            for (uint64_t q = q0; q < q1; ++q) {
                uint64_t qmod3 = q % 3;
                uint64_t q_div3 = q / 3;
                uint64_t base_a = 3 * q;
                uint64_t out_i0 = 2 * q;

                // r = 1: a = 3q + 1, a % 9 in {1, 4, 7} (never in {2, 8})
                uint64_t a1 = base_a + 1;
                uint64_t b1 = (2 * a1) % mod_p;
                uint32_t v1 = cur[unit_idx(b1)];
                nxt[out_i0] = static_cast<uint16_t>(v1);
                local_sum += v1;
                if (v1 < local_min) { local_min = static_cast<uint16_t>(v1); local_amin = a1; }
                if (v1 > local_max) { local_max = static_cast<uint16_t>(v1); local_amax = a1; }

                // r = 2: a = 3q + 2, a % 9 == 2 iff q%3==0, a % 9 == 8 iff q%3==2
                uint64_t a2 = base_a + 2;
                uint64_t b2 = (2 * a2) % mod_p;
                uint32_t v2 = cur[unit_idx(b2)];
                if (qmod3 != 1) {
                    // (2*a2 - 1) / 3 = (6q + 3) / 3 = 2q + 1
                    uint64_t c2 = (2 * q + 1) % mod_p;
                    v2 += cur[unit_idx(c2)];
                    if (v2 > 65500) local_ovf = 1;
                }
                (void)q_div3;
                nxt[out_i0 + 1] = static_cast<uint16_t>(v2);
                local_sum += v2;
                if (v2 < local_min) { local_min = static_cast<uint16_t>(v2); local_amin = a2; }
                if (v2 > local_max) { local_max = static_cast<uint16_t>(v2); local_amax = a2; }
            }
            t_sum[tid] = local_sum;
            t_min[tid] = local_min;
            t_max[tid] = local_max;
            t_amin[tid] = local_amin;
            t_amax[tid] = local_amax;
            t_ovf[tid] = local_ovf;
        };

        if (nt == 1) {
            worker(0);
        } else {
            std::vector<std::thread> pool;
            pool.reserve(nt);
            for (unsigned t = 0; t < nt; ++t) pool.emplace_back(worker, t);
            for (auto& th : pool) th.join();
        }

        __uint128_t sum_val = 0;
        uint16_t nmin = std::numeric_limits<uint16_t>::max();
        uint16_t nmax = 0;
        uint64_t amin = 0, amax = 0;
        bool ovf = false;
        for (unsigned t = 0; t < nt; ++t) {
            sum_val += t_sum[t];
            if (t_ovf[t]) ovf = true;
            if (t_min[t] < nmin) { nmin = t_min[t]; amin = t_amin[t]; }
            if (t_max[t] > nmax) { nmax = t_max[t]; amax = t_amax[t]; }
        }
        if (ovf) {
            std::cerr << "FATAL: uint16_t overflow at k=" << k << "\n";
            return 2;
        }
        auto tk1 = std::chrono::steady_clock::now();
        double sec = std::chrono::duration<double>(tk1 - tk0).count();
        record_row(k, units_cur, sum_val, nmin, nmax, amin, amax, sec);

        cur.swap(nxt);
        mod_prev = mod_cur;
        units_prev = units_cur;
        if (!all_verified) break;
    }

    auto t_end = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t_end - t_start).count();

    std::string out_path = "scripts/route_b_cprime_exact_results.json";
    std::ofstream out(out_path);
    out << std::setprecision(12);
    out << "{\n"
        << "  \"experiment\": \"route_b_cprime_exact\",\n"
        << "  \"max_k\": " << max_k << ",\n"
        << "  \"threads\": " << num_threads << ",\n"
        << "  \"total_unit_classes_processed\": " << total_classes_processed << ",\n"
        << "  \"total_elapsed_s\": " << total_sec << ",\n"
        << "  \"k10_anchor_ok\": " << (k10_anchor_ok ? "true" : "false") << ",\n"
        << "  \"min_c_k\": " << global_min_c << ",\n"
        << "  \"min_c_k_at\": {\"k\": " << argmin_k << ", \"N_min\": " << global_argmin_val << "},\n"
        << "  \"max_C_k\": " << global_max_C << ",\n"
        << "  \"max_C_k_at\": {\"k\": " << argmax_k << ", \"N_max\": " << global_argmax_val << "},\n"
        << "  \"overflow_count\": 0,\n"
        << "  \"verified\": " << (all_verified && k10_anchor_ok ? "true" : "false") << ",\n"
        << "  \"rows\": [\n"
        << json_rows.str() << "\n"
        << "  ]\n"
        << "}\n";
    out.close();

    std::cout << "DONE total_unit_classes=" << total_classes_processed
              << " total_s=" << std::setprecision(3) << total_sec
              << " k10_anchor_ok=" << (k10_anchor_ok ? "true" : "false")
              << " verified=" << (all_verified && k10_anchor_ok ? "true" : "false")
              << " out=" << out_path << "\n";
    return (all_verified && k10_anchor_ok) ? 0 : 1;
}
