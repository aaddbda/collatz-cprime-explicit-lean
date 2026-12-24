# arXiv Submission Checklist — Route B (`math.NT`, cross-list `cs.LO`)

- **Title**: *Quantitative Constructivization of Pruned Inverse-Tree Collision Bounds, Proof-Mining Barriers, and Finitary Metastability in Lean 4*
- **Author**: Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`)
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-list**: `cs.LO` (Logic in Computer Science)
- **License**: Apache 2.0 (code) / CC BY 4.0 (paper)
- **Target Repo**: `https://github.com/aaddbda/collatz-cprime-explicit-lean` (release `v1.1.0`)
- **Zenodo Concept DOI**: `10.5281/zenodo.25604082` (`v1.1.0` Version DOI: `10.5281/zenodo.25604083`)

## Pre-Submission Verification
- [x] Single-file LaTeX (`route_b_cprime_explicit.tex`) with inline `thebibliography` (14 references, including Tao 2008).
- [x] Compiles cleanly with `tectonic` (0 errors, 0 warnings, 0 Overfull/Underfull `\hbox`).
- [x] Explicit academic boundary statement in Abstract & Section 1: unconditional forward Collatz odd and full-`ℕ` stopping-time density increments are `0`; theoretical primitive-recursive computability distinguished from tight numerical `(c₀, C₀)`.
- [x] All 5 Lean 4.36.0 modules (`6,298` lines, `355/355` public theorems: `324` bare + `31` attr, `4` zero-axiom) pass `lake build` (`8,296` jobs, `0` errors, `0` warnings, `0` `sorry`) and `lake env lean --stdin < verify_route_b_axioms.lean` (exit `0`).
- [x] All 6 C++17 verification suites (`~7.88 × 10^8` classes/samples/words) compile cleanly (`std::fabs`, GCC 13 compatible) and pass with `overflow=0`, `verified=true`.
- [x] Downstream audit (`RawStrips → GroupRecovery → OneInput → CPrime`) confirms zero second compactness or `sInf` open-induction step.
- [x] Zenodo GitHub integration enabled, Release `v1.1.0` published, permanent Zenodo DOI #5 minted (`10.5281/zenodo.25604082` / `v1.1.0`: `10.5281/zenodo.25604083`), and backfilled into `CITATION.cff`, `README.md`, and `route_b_cprime_explicit.tex`.
- [ ] Upload `route_b_cprime_explicit.tex` (only `.tex`, no `.pdf`) to arXiv after first-time `math.NT` endorsement (`QU7XZI`) clears, and inspect compiled preview.
