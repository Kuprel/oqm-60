# Uniform average mixing on paths with 4p − 1 vertices

Brett Kuprel · [Manuscript (PDF)](output/pdf/A60.pdf) · [Lean theorems](../A60/FourPrime.lean) · [Combined verification log](../output/verification.txt)

For every prime **p ≥ 7**, the path with **N = 4p − 1** sites admits a random readout time that gives every site probability **1/N**, whatever the initial site. The same distribution works for all starting sites. It uses at most **m² + m + 1** distinct positive times, where **m = 2p − 1**.

This family includes three cases listed as open in [Open Quantum Problems A60](https://openquantumproblems.com/p/A60) on 16 December 2026. The [general proof](../README.md) establishes [Viren's Conjecture 1.5](https://arxiv.org/abs/2612.12347v2) for every path with at least two vertices. The proof here gives an upper bound on the number of times. It leaves the minimum and the explicit times and weights undetermined.

| Prime | Modulus | Sites | Maximum number of times needed |
| ---: | ---: | ---: | ---: |
| 17 | 68 | 67 | 1,123 |
| 19 | 76 | 75 | 1,407 |
| 23 | 92 | 91 | 2,071 |

## What Lean proves

[`A60.four_prime`](../A60/FourPrime.lean) proves the full family, including strict positivity, distinct times, the support bound and the exact averaged probability for every ordered vertex pair. [`A60.FourPrime.path67`](../A60/FourPrime.lean) specializes it to 67 vertices. The definitions [`walk` and `mixingMatrix`](../A60/PathWalk.lean) use the exponential of the actual path adjacency matrix and the squared complex modulus of each entry.

1. [Phases.lean](../A60/Phases.lean) derives the restriction on integer relations using the cyclotomic polynomial of order 8p. A mixture of random signs and phases with a single real slot respects the restriction.
2. [Moments.lean](../A60/Moments.lean) checks the first, sum and difference moments. The phase average lies strictly beyond the target along the same ray.
3. [PhaseOrbits.lean](../A60/PhaseOrbits.lean) and [Transfer.lean](../A60/Transfer.lean) use orbit closure, Haar averaging and convexity to recover actual positive times.
4. [Lift.lean](../A60/Lift.lean) and [PathWalk.lean](../A60/PathWalk.lean) translate the reduced moments into uniformity on the full walk, including the zero mode.

## Reproduce

Install Elan and Python 3.9 or newer. The toolchain file pins Lean 4.33.0 and the manifest pins Mathlib v4.33.0 at `db584cd6d46c92f209a44c0f1c829460d327499d`. Run these commands from the `four-prime` directory.

```sh
(cd .. && lake exe cache get)
../verify.sh
```

The [shared script](../verify.sh) checks both proofs, including [Statement.lean](../Statement.lean), the axiom reports in [Audit.lean](../Audit.lean) and the A60 kernel replay. The [original log](output/verification.txt) records the earlier standalone run for the prime family.

To regenerate the paper from [A60.tex](A60.tex), install Tectonic and run `uv run render.py`.

## Sources and licenses

The moment criterion comes from [Musung Kang](https://arxiv.org/abs/2609.14463) and [Shourya Viren](https://arxiv.org/abs/2612.12347v2). The path, orbit and transfer files adapt results from [The Omega Institute's trureturing project](https://github.com/the-omega-institute/trureturing/tree/a5fc22ff90c8941d615252be996839e9e61fcd14/D5/S3). See [NOTICE](NOTICE) for source paths and changes. The three adapted files retain [Apache 2.0](../LICENSE-Apache-2.0). The other original source code is under [MIT](LICENSE).
