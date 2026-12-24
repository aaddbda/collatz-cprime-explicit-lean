#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <thread>
#include <vector>

namespace {

inline long double ceil_pos_ld(long double x) {
    long double m = x > 0.0L ? x : 0.0L;
    return std::ceil(m) + 1.0L;
}

inline long double block_ceiling_ld(int B) {
    static const long double kLog3 = std::log(3.0L);
    static const long double kLog2 = std::log(2.0L);
    return static_cast<long double>(B) * kLog3 + static_cast<long double>(B + 1) * kLog2;
}

struct Suite1Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    uint64_t width_checked = 0;
    uint64_t overflows = 0;
};

struct Suite2Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    long double max_gibbs_err = 0.0L;
    uint64_t overflows = 0;
};

struct Suite3Stats {
    uint64_t samples = 0;
    uint64_t mix_viol = 0;
    uint64_t cap_viol = 0;
    uint64_t drop_viol = 0;
    long double max_drop_excess = 0.0L;
    uint64_t overflows = 0;
};

struct Suite4Stats {
    uint64_t samples = 0;
    uint64_t viol = 0;
    uint64_t overflows = 0;
};

void run_suite1(uint64_t count, uint64_t seed, Suite1Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<int> distB(1, 12);
    std::uniform_int_distribution<int> distm(0, 12);
    std::uniform_real_distribution<double> distDelta(0.01, 2.0);
    std::uniform_real_distribution<double> distAlpha(0.01, 1.0);
    std::uniform_real_distribution<double> distC(0.0, 50.0);
    const long double log3 = std::log(3.0L);
    const long double logT = std::log(3.0L);
    for (uint64_t i = 0; i < count; ++i) {
        int B = distB(rng);
        int m = distm(rng);
        long double delta = static_cast<long double>(distDelta(rng));
        long double alpha = static_cast<long double>(distAlpha(rng));
        long double C = static_cast<long double>(distC(rng));
        long double M = static_cast<long double>(m) * log3 + 1.0L;
        long double gamma = delta / (2.0L * M);
        long double denom1 = delta - gamma * M;
        long double denom2 = gamma * (alpha / 4.0L);
        if (!(M > 0.0L && gamma > 0.0L && denom1 > 0.0L && denom2 > 0.0L)) {
            ++out.viol;
            continue;
        }
        long double arg = std::max(M / denom1, C / denom2);
        long double l = ceil_pos_ld(arg);
        if (!std::isfinite(l) || !std::isfinite(arg)) {
            ++out.overflows;
            continue;
        }
        if (l < 1.0L) ++out.viol;
        if (M + gamma * l * M > delta * l + 1e-12L * std::max(1.0L, delta * l)) ++out.viol;
        if (C > gamma * l * (alpha / 4.0L) + 1e-12L * std::max(1.0L, C)) ++out.viol;

        long double exponent = l * M / alpha;
        if (exponent <= 40.0L) {
            long double K = ceil_pos_ld(std::exp(exponent));
            long double t = K + 1.0L;
            if (l * M > alpha * std::log(1.0L + t) + 1e-12L * std::max(1.0L, l * M)) {
                ++out.viol;
            }
            ++out.width_checked;
        }
        long double T = 1.0L + std::exp(std::min<long double>(logT * 4.0L, 10.0L));
        long double bc = block_ceiling_ld(B);
        long double fee = (M + bc / gamma) * l;
        long double er = fee + 1.0L / gamma + 2.0L * M * T * l + 1.0L;
        if (!std::isfinite(er) || !(er > 0.0L)) {
            ++out.viol;
        }
    }
    out.samples = count;
}

inline long double kl_div(const std::vector<long double>& p, const std::vector<long double>& q) {
    long double s = 0.0L;
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] > 0.0L) {
            s += p[i] * (std::log(p[i]) - std::log(q[i]));
        }
    }
    return s;
}

inline long double shannon_ent(const std::vector<long double>& p) {
    long double s = 0.0L;
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] > 0.0L) {
            s -= p[i] * std::log(p[i]);
        }
    }
    return s;
}

void run_suite2(uint64_t count, uint64_t seed, Suite2Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::uniform_int_distribution<int> gChoice(0, 1);
    std::vector<long double> a, b, c, t2, Q, lQ, rQ, lsQ, rsQ;
    a.reserve(9); b.reserve(9); c.reserve(9); t2.reserve(9);
    Q.reserve(81); lQ.reserve(9); rQ.reserve(9); lsQ.reserve(9); rsQ.reserve(9);
    for (uint64_t s = 0; s < count; ++s) {
        const size_t G = gChoice(rng) ? 9 : 3;
        a.assign(G, 0.0L);
        b.assign(G, 0.0L);
        const bool adv = (s % 5 == 0);
        long double sa = 0.0L, sb = 0.0L;
        for (size_t i = 0; i < G; ++i) {
            long double va = static_cast<long double>(u01(rng));
            long double vb = static_cast<long double>(u01(rng));
            if (adv && va < 0.35L) va = 0.0L;
            if (adv && vb < 0.35L) vb = 0.0L;
            if (adv) { va *= va; vb *= vb; }
            a[i] = va; b[i] = vb;
            sa += va; sb += vb;
        }
        if (sa == 0.0L) { a[s % G] = 1.0L; sa = 1.0L; }
        if (sb == 0.0L) { b[(s + 1) % G] = 1.0L; sb = 1.0L; }
        for (size_t i = 0; i < G; ++i) { a[i] /= sa; b[i] /= sb; }

        c.assign(G, 0.0L);
        long double bmax = 0.0L;
        for (size_t i = 0; i < G; ++i) bmax = std::max(bmax, b[i]);
        long double q_atom = -std::log(bmax);

        for (size_t x = 0; x < G; ++x) {
            long double sum = 0.0L;
            for (size_t y = 0; y < G; ++y) {
                size_t xm = (x + G - y) % G;
                sum += a[xm] * b[y];
            }
            c[x] = sum;
        }
        long double ma = 0.0L, mc = 0.0L;
        for (size_t i = 0; i < G; ++i) {
            ma += a[i] * a[i];
            mc += c[i] * c[i];
        }
        if (!(ma > 0.0L && mc > 0.0L && std::isfinite(ma) && std::isfinite(mc))) {
            ++out.overflows;
            continue;
        }
        t2.assign(G, 0.0L);
        for (size_t i = 0; i < G; ++i) t2[i] = (a[i] * a[i]) / ma;

        Q.assign(G * G, 0.0L);
        lQ.assign(G, 0.0L);
        rQ.assign(G, 0.0L);
        lsQ.assign(G, 0.0L);
        rsQ.assign(G, 0.0L);
        for (size_t x = 0; x < G; ++x) {
            for (size_t y = 0; y < G; ++y) {
                size_t z = (x + y) % G;
                long double qv = a[x] * b[y] * c[z] / mc;
                Q[x * G + y] = qv;
                lQ[x] += qv;
                rQ[y] += qv;
                lsQ[z] += qv;
                rsQ[y] += qv;
            }
        }
        long double klL = kl_div(lQ, t2);
        long double klR = kl_div(rQ, b);
        long double HQ = shannon_ent(Q);
        long double HlQ = shannon_ent(lQ);
        long double HrQ = shannon_ent(rQ);
        long double HlsQ = shannon_ent(lsQ);
        long double HrsQ = shannon_ent(rsQ);
        long double miQ = HlQ + HrQ - HQ;
        long double miSQ = HlsQ + HrsQ - HQ;
        long double drop2 = std::log(ma / mc);

        long double err = std::fabsl(drop2 - (klL + 2.0L * klR + miQ + miSQ));
        if (err > out.max_gibbs_err) out.max_gibbs_err = err;
        if (err > 1e-10L) ++out.viol;
        if (drop2 < -1e-12L) ++out.viol;
        if (miQ + miSQ > 2.0L * drop2 + 1e-10L) ++out.viol;
        if (q_atom - drop2 > HQ - HlQ + 1e-10L) ++out.viol;

        // Check score2_identity, score2_le, score2_le_ent for left marginal lQ
        long double elog = 0.0L;
        for (size_t x = 0; x < G; ++x) {
            if (lQ[x] > 0.0L) elog += lQ[x] * std::log(a[x]);
        }
        long double score = HlQ + 2.0L * elog;
        long double logma = std::log(ma);
        if (std::fabsl(score - (logma - klL)) > 1e-10L) ++out.viol;
        if (score > logma + 1e-10L) ++out.viol;
        if (score > -HlQ + 1e-10L) ++out.viol;
    }
    out.samples = count;
}

void run_suite3(uint64_t count, uint64_t seed, Suite3Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::uniform_int_distribution<int> distG(2, 6);
    std::uniform_int_distribution<int> distK(1, 5);
    std::uniform_int_distribution<int> distB(1, 4);
    for (uint64_t s = 0; s < count; ++s) {
        // Part A: permutation mixture moment2 inequality
        const size_t n = static_cast<size_t>(distG(rng));
        const size_t K = static_cast<size_t>(distK(rng));
        long double a[6], w[5], mix[6];
        long double sa = 0.0L, sw = 0.0L;
        for (size_t i = 0; i < n; ++i) {
            a[i] = static_cast<long double>(u01(rng));
            sa += a[i];
            mix[i] = 0.0L;
        }
        if (sa == 0.0L) { a[0] = 1.0L; sa = 1.0L; }
        for (size_t i = 0; i < n; ++i) a[i] /= sa;
        for (size_t j = 0; j < K; ++j) {
            w[j] = static_cast<long double>(u01(rng));
            sw += w[j];
        }
        if (sw == 0.0L) { w[0] = 1.0L; sw = 1.0L; }
        for (size_t j = 0; j < K; ++j) w[j] /= sw;
        for (size_t j = 0; j < K; ++j) {
            size_t shift = rng() % n;
            bool rev = (rng() & 1ULL) != 0;
            for (size_t i = 0; i < n; ++i) {
                size_t idx = rev ? (n - 1 - ((i + shift) % n)) : ((i + shift) % n);
                mix[i] += w[j] * a[idx];
            }
        }
        long double m_mix = 0.0L, m_a = 0.0L;
        for (size_t i = 0; i < n; ++i) {
            m_mix += mix[i] * mix[i];
            m_a += a[i] * a[i];
        }
        if (m_mix > m_a + 1e-12L) ++out.mix_viol;

        // Part B: synthetic admissible CollisionBlock pair (p, q)
        // SmallRow with t in {1,2}, r in {0,1}, distinct mod 2^t, x <= 2^(2B)
        int B = distB(rng);
        int tp = 1 + static_cast<int>(rng() % 2);
        int rp = static_cast<int>(rng() % (tp + 1));
        int tq = 1 + static_cast<int>(rng() % 2);
        int rq = static_cast<int>(rng() % (tq + 1));
        uint32_t mod2p = 1u << tp;
        uint32_t mod2q = 1u << tq;
        int ap_max = 1 << (2 * B);
        int aq_max = 1 << (2 * B);
        int pow3p = 1;
        for (int i = 0; i < rp; ++i) pow3p *= 3;
        int pow3q = 1;
        for (int i = 0; i < rq; ++i) pow3q *= 3;
        int pow3pq = pow3p * pow3q;

        // Pick nonempty residue subsets (at most 4 elements)
        int Ap[4], Aq[4];
        int cardp = 0, cardq = 0;
        uint32_t maskp = static_cast<uint32_t>(1 + (rng() % ((1u << mod2p) - 1u)));
        uint32_t maskq = static_cast<uint32_t>(1 + (rng() % ((1u << mod2q) - 1u)));
        for (uint32_t r = 0; r < mod2p; ++r) {
            if (maskp & (1u << r)) {
                int mult_lim = (ap_max - static_cast<int>(r)) / static_cast<int>(mod2p);
                int k = (mult_lim > 0) ? static_cast<int>(rng() % (mult_lim + 1)) : 0;
                Ap[cardp++] = static_cast<int>(r) + k * static_cast<int>(mod2p);
            }
        }
        for (uint32_t r = 0; r < mod2q; ++r) {
            if (maskq & (1u << r)) {
                int mult_lim = (aq_max - static_cast<int>(r)) / static_cast<int>(mod2q);
                int k = (mult_lim > 0) ? static_cast<int>(rng() % (mult_lim + 1)) : 0;
                Aq[cardq++] = static_cast<int>(r) + k * static_cast<int>(mod2q);
            }
        }
        if (cardp == 0 || cardq == 0) continue;

        int pairs_p = 0, pairs_q = 0, pairs_pq = 0;
        int noise_cnt[9] = {};
        int pow2q = 1 << tq;
        for (int i = 0; i < cardp; ++i) {
            for (int j = 0; j < cardp; ++j) {
                if ((Ap[i] - Ap[j]) % pow3p == 0) {
                    ++pairs_p;
                    int sh = (pow2q * ((Ap[i] - Ap[j]) / pow3p)) % pow3q;
                    if (sh < 0) sh += pow3q;
                    ++noise_cnt[sh];
                }
            }
        }
        for (int i = 0; i < cardq; ++i) {
            for (int j = 0; j < cardq; ++j) {
                if ((Aq[i] - Aq[j]) % pow3q == 0) ++pairs_q;
            }
        }
        int Apq[16];
        int cardpq = 0;
        for (int i = 0; i < cardp; ++i) {
            for (int j = 0; j < cardq; ++j) {
                Apq[cardpq++] = pow2q * Ap[i] + pow3p * Aq[j];
            }
        }
        for (int i = 0; i < cardpq; ++i) {
            for (int j = 0; j < cardpq; ++j) {
                if ((Apq[i] - Apq[j]) % pow3pq == 0) ++pairs_pq;
            }
        }
        long double energy_p = rp * std::log(3.0L) + std::log(static_cast<long double>(pairs_p))
            - 2.0L * std::log(static_cast<long double>(cardp));
        long double energy_q = rq * std::log(3.0L) + std::log(static_cast<long double>(pairs_q))
            - 2.0L * std::log(static_cast<long double>(cardq));
        long double energy_pq = (rp + rq) * std::log(3.0L)
            + std::log(static_cast<long double>(pairs_pq))
            - 2.0L * std::log(static_cast<long double>(cardpq));
        int tower = tp + (2 * B + 1);
        long double pow2_tower = std::ldexp(1.0L, tower);
        long double strength = energy_p + std::log(static_cast<long double>(cardp))
            - rp * std::log(3.0L)
            - std::log(1.0L + pow2_tower / static_cast<long double>(pow3pq));
        long double cap = std::exp(-strength);
        for (int y = 0; y < pow3q; ++y) {
            long double ny = static_cast<long double>(noise_cnt[y])
                / static_cast<long double>(pairs_p);
            if (ny > cap + 1e-12L * std::max(1.0L, cap)) {
                ++out.cap_viol;
            }
        }
        // Check drop2(law q, noise p q) <= 2 * (energy_p + energy_q - energy_pq)
        long double lq[9] = {}, nq[9] = {}, cv[9] = {};
        for (int i = 0; i < cardq; ++i) lq[Aq[i] % pow3q] += 1.0L / static_cast<long double>(cardq);
        for (int y = 0; y < pow3q; ++y) nq[y] = static_cast<long double>(noise_cnt[y])
            / static_cast<long double>(pairs_p);
        for (int x = 0; x < pow3q; ++x) {
            long double sum = 0.0L;
            for (int y = 0; y < pow3q; ++y) {
                int xm = (x + pow3q - y) % pow3q;
                sum += lq[xm] * nq[y];
            }
            cv[x] = sum;
        }
        long double mq = 0.0L, mcv = 0.0L;
        for (int x = 0; x < pow3q; ++x) {
            mq += lq[x] * lq[x];
            mcv += cv[x] * cv[x];
        }
        long double drop2 = std::log(mq / mcv);
        long double rhs = 2.0L * (energy_p + energy_q - energy_pq);
        long double excess = drop2 - rhs;
        if (excess > out.max_drop_excess) out.max_drop_excess = excess;
        if (excess > 1e-10L) ++out.drop_viol;
    }
    out.samples = count;
}

void run_suite4(uint64_t count, uint64_t seed, Suite4Stats& out) {
    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<int> distN(1, 16);
    std::uniform_int_distribution<int> distL(1, 6);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    long double f[17], g[17], a[17], w[17], u[17], e[17];
    for (uint64_t s = 0; s < count; ++s) {
        int n = distN(rng);
        int l = distL(rng);
        long double B = 0.2L + static_cast<long double>(u01(rng)) * 3.0L;
        long double M = 0.5L + static_cast<long double>(u01(rng)) * 3.0L;
        long double alpha = 0.05L + static_cast<long double>(u01(rng)) * 0.9L;
        long double gamma = 0.05L + static_cast<long double>(u01(rng)) * 0.9L;
        long double T = 0.2L + static_cast<long double>(u01(rng)) * 4.0L;
        f[0] = g[0] = a[0] = w[0] = u[0] = e[0] = 0.0L;
        for (int i = 0; i < n; ++i) {
            long double df = (static_cast<long double>(u01(rng)) * 1.4L - 0.4L) * B;
            if (df > B) df = B;
            long double de = static_cast<long double>(u01(rng)) * M;
            long double dg = static_cast<long double>(u01(rng)) * 1.2L;
            long double dw = static_cast<long double>(u01(rng)) * 2.0L;
            long double du = static_cast<long double>(u01(rng)) * 1.0L;
            f[i + 1] = f[i] + df;
            e[i + 1] = e[i] + de;
            g[i + 1] = g[i] + dg;
            w[i + 1] = w[i] + dw;
            u[i + 1] = u[i] + du;
            a[i + 1] = a[i] + static_cast<long double>(u01(rng)) * 1.5L;
        }
        // Enforce Bills(n, l) by increasing `a` minimally on each window if needed
        if (l <= n) {
            for (int i = 0; i + l <= n; ++i) {
                long double lhs = (f[i + l] - f[i]) + gamma * l * ((e[i + 1] - e[i]) - (g[i + 1] - g[i]));
                long double rhs = (a[i + l] - a[i]) + gamma * l * alpha
                    + gamma * alpha * (w[i + l] - w[i]) + gamma * l * T * (u[i + l] - u[i]);
                if (lhs > rhs) {
                    long double need = lhs - rhs + 1e-12L;
                    for (int j = i + l; j <= n; ++j) a[j] += need;
                }
            }
        }
        long double fee = (M + B / gamma) * static_cast<long double>(l);
        long double bound = g[n] + alpha * (n + w[n]) + fee
            + std::max(a[n] - f[n], 0.0L) / gamma + T * l * u[n];
        if (!std::isfinite(bound)) {
            ++out.overflows;
            continue;
        }
        if (e[n] > bound + 1e-9L * std::max(1.0L, std::fabsl(bound))) {
            ++out.viol;
        }
    }
    out.samples = count;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const unsigned nthreads = std::min(16u, std::max(4u, std::thread::hardware_concurrency()));
    const uint64_t N1 = 40000000ULL;
    const uint64_t N2 = 20000000ULL;
    const uint64_t N3 = 20000000ULL;
    const uint64_t N4 = 20000000ULL;

    std::vector<Suite1Stats> s1(nthreads);
    std::vector<Suite2Stats> s2(nthreads);
    std::vector<Suite3Stats> s3(nthreads);
    std::vector<Suite4Stats> s4(nthreads);
    std::vector<std::thread> threads;
    threads.reserve(nthreads);
    for (unsigned t = 0; t < nthreads; ++t) {
        uint64_t c1 = N1 / nthreads + (t < N1 % nthreads ? 1 : 0);
        uint64_t c2 = N2 / nthreads + (t < N2 % nthreads ? 1 : 0);
        uint64_t c3 = N3 / nthreads + (t < N3 % nthreads ? 1 : 0);
        uint64_t c4 = N4 / nthreads + (t < N4 % nthreads ? 1 : 0);
        threads.emplace_back([&, t, c1, c2, c3, c4]() {
            run_suite1(c1, 0xB401000000ULL + t * 997ULL, s1[t]);
            run_suite2(c2, 0xB402000000ULL + t * 997ULL, s2[t]);
            run_suite3(c3, 0xB403000000ULL + t * 997ULL, s3[t]);
            run_suite4(c4, 0xB404000000ULL + t * 997ULL, s4[t]);
        });
    }
    for (auto& th : threads) th.join();

    Suite1Stats r1; Suite2Stats r2; Suite3Stats r3; Suite4Stats r4;
    for (unsigned t = 0; t < nthreads; ++t) {
        r1.samples += s1[t].samples; r1.viol += s1[t].viol;
        r1.width_checked += s1[t].width_checked; r1.overflows += s1[t].overflows;
        r2.samples += s2[t].samples; r2.viol += s2[t].viol;
        r2.max_gibbs_err = std::max(r2.max_gibbs_err, s2[t].max_gibbs_err);
        r2.overflows += s2[t].overflows;
        r3.samples += s3[t].samples; r3.mix_viol += s3[t].mix_viol;
        r3.cap_viol += s3[t].cap_viol; r3.drop_viol += s3[t].drop_viol;
        r3.max_drop_excess = std::max(r3.max_drop_excess, s3[t].max_drop_excess);
        r3.overflows += s3[t].overflows;
        r4.samples += s4[t].samples; r4.viol += s4[t].viol; r4.overflows += s4[t].overflows;
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    uint64_t total = r1.samples + r2.samples + r3.samples + r4.samples;
    uint64_t total_ovf = r1.overflows + r2.overflows + r3.overflows + r4.overflows;
    bool verified = (total == 100000000ULL) && (total_ovf == 0) &&
                    (r1.viol == 0) && (r2.viol == 0) &&
                    (r3.mix_viol == 0) && (r3.cap_viol == 0) && (r3.drop_viol == 0) &&
                    (r4.viol == 0);

    std::cout << std::fixed << std::setprecision(3)
              << "route_b4_uniform_verify: total=" << total
              << " threads=" << nthreads
              << " elapsed=" << elapsed << "s"
              << " verified=" << (verified ? "true" : "false") << "\n"
              << "  suite1(long_window/width/excess): n=" << r1.samples
              << " width_checked=" << r1.width_checked
              << " viol=" << r1.viol << " ovf=" << r1.overflows << "\n"
              << "  suite2(gibbs2/score2): n=" << r2.samples
              << " viol=" << r2.viol
              << " max_gibbs_err=" << std::scientific << std::setprecision(3)
              << static_cast<double>(r2.max_gibbs_err)
              << std::fixed << " ovf=" << r2.overflows << "\n"
              << "  suite3(mix/noise_cap/drop2): n=" << r3.samples
              << " mix_viol=" << r3.mix_viol
              << " cap_viol=" << r3.cap_viol
              << " drop_viol=" << r3.drop_viol
              << " max_drop_excess=" << std::scientific << std::setprecision(3)
              << static_cast<double>(r3.max_drop_excess)
              << std::fixed << " ovf=" << r3.overflows << "\n"
              << "  suite4(slide_bill): n=" << r4.samples
              << " viol=" << r4.viol << " ovf=" << r4.overflows << "\n";

    std::ofstream jf("/home/canary/antigravity/scripts/route_b4_uniform_verify_results.json");
    jf << "{\n"
       << "  \"script\": \"scripts/route_b4_uniform_verify.cpp\",\n"
       << "  \"threads\": " << nthreads << ",\n"
       << "  \"total_samples\": " << total << ",\n"
       << "  \"elapsed_sec\": " << std::fixed << std::setprecision(3) << elapsed << ",\n"
       << "  \"overflows\": " << total_ovf << ",\n"
       << "  \"suite1_samples\": " << r1.samples << ",\n"
       << "  \"suite1_width_checked\": " << r1.width_checked << ",\n"
       << "  \"suite1_viol\": " << r1.viol << ",\n"
       << "  \"suite2_samples\": " << r2.samples << ",\n"
       << "  \"suite2_viol\": " << r2.viol << ",\n"
       << "  \"suite2_max_gibbs_err\": " << std::scientific << std::setprecision(6)
       << static_cast<double>(r2.max_gibbs_err) << ",\n"
       << "  \"suite3_samples\": " << r3.samples << ",\n"
       << "  \"suite3_mix_viol\": " << r3.mix_viol << ",\n"
       << "  \"suite3_cap_viol\": " << r3.cap_viol << ",\n"
       << "  \"suite3_drop_viol\": " << r3.drop_viol << ",\n"
       << "  \"suite3_max_drop_excess\": " << std::scientific << std::setprecision(6)
       << static_cast<double>(r3.max_drop_excess) << ",\n"
       << "  \"suite4_samples\": " << r4.samples << ",\n"
       << "  \"suite4_viol\": " << r4.viol << ",\n"
       << "  \"verified\": " << (verified ? "true" : "false") << "\n"
       << "}\n";
    return verified ? 0 : 1;
}
