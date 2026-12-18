# Uniform average mixing on paths and parity collisions

Brett Kuprel

This repository contains the general classification and a [second proof for paths with $4p-1$ vertices](four-prime/README.md) for every prime $p\ge 7$. Both proofs use the [same path spectrum and quantum walk](A60/PathWalk.lean). All project-specific Lean modules are included here. With Elan and Python 3.9 or newer installed, run `lake exe cache get` and then `./verify.sh` from the repository root to check both proofs.

[Paper](output/pdf/A60.pdf) · [TeX source](A60.tex) · [A60 catalogue entry](https://openquantumproblems.com/p/A60) · [Axiom and replay log](output/verification.txt) · [Exact finite results](output/arithmetic.txt) · [Archived prime-family repository](https://github.com/Kuprel/oqm-a60-four-prime)

**Status.** Lean 4.33.0 verified the complete equivalence for every integer $q\ge 3$, the divisibility classification and the support bound. The [standalone verification run](output/verification.txt) rebuilt and replayed all 61 A60 library modules. It checked the axiom dependencies of every library declaration and recorded individual reports for 273 results, including `checked_path_statement` and `A60.four_prime`.

On 17 December 2026, [Open Quantum Problems](https://github.com/jpbruneton/open_quantum_problems/issues/147#issuecomment-7814381976) marked A60 **Claimed solved** and awarded the **Lean verified** badge to the [formalization at `df9d5d9`](https://github.com/Kuprel/oqm-60/tree/df9d5d993db363c83a0f813be2e1c654da42c686). The [review report](https://github.com/jpbruneton/open_quantum_problems/blob/d68c1bb267d008830a1a835ff752b54993f17d71/docs/reviews/2026-12-17-literature-update.md#issue-147-a60-four-claimed-solutions-of-virens-conjecture-kuprel-quantum4242-soorig-vinnor) lists four claimed solutions. The reviewers inspected the Lean statements and reran the Python checks. They did not rerun the Lean build. The [updated standalone log](https://github.com/Kuprel/oqm-60/blob/11991b4ce883e5d8d55a98a7541c22ea18ed63f4/output/verification.txt#L67-L68) records the requested check of `Statement.lean`.

For a path with $N=q-1$ vertices, can one distribution of observation times make the quantum walk uniform for every starting vertex? For every integer $q\ge 3$, the answer is yes exactly when no two equal spectral gaps have opposite index parity. This is [Viren's Conjecture 1.5](https://arxiv.org/abs/2612.12347v2).

Equivalently, uniform average mixing fails exactly when $15\mid q$, $21\mid q$, or both $6\mid q$ and $q\ge 12$. In particular $q=6$ is allowed. Whenever mixing is possible, a law with at most $\lfloor N^2/4\rfloor+1$ distinct positive times suffices. For $P_{67}$, $q=68$ and the bound is 1,123 times.

## Related proofs

This is a separate proof of the classification. We make no priority claim. [Quantum4242's November 27 preprint](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/tag/v0.1.0) proposes the same classification. The [December 16 release](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/tag/v1.0.1) also gives the support bound on prescribed arithmetic grids. [soorig's December 13 Lean proof](https://github.com/soorig/1D-spin-chain-UAM/blob/5996a844fb207981c9efb83c482afe2c0ba84558/PathUAM/Main.lean) treats finite laws. [vinnor's December 15 proof](https://github.com/vinnor/proof-ledger/tree/94894520c8ed730a7835c3fcbb80156ca3f3e9d1/conjectures/viren-path-mixing-1-5) includes Python checks. These sources were located after the Lean proof here had built. The verification log applies to this project alone.

## Main theorems

[Statement.lean](Statement.lean) gives a short check of the formulation. The statement uses Mathlib's path graph, matrix exponential, complex squared modulus, measure and integral. The proof unfolds the project definitions and simplifies the indices. It imports the theorem proved by this project.

Import `A60.Classification` to access the [complete statement](A60/Classification.lean). The only hypotheses of the following equivalences are that $q$ is a natural number and $q\ge 3$.

| Theorem | Conclusion |
| --- | --- |
| `A60.uniform_average_mixing_iff_parity` | A single Borel probability measure on the real time axis averages every entry of the mixing matrix to $1/(q-1)$ if and only if equal gaps have the same index parity. |
| `A60.viren` | The same equivalence using `BorelLaw` and `ParityConsistent`. |
| `A60.classification` | Such a measure exists if and only if the three divisibility obstructions are absent. |

[PathWalk](A60/PathWalk.lean) defines the walk as the matrix exponential of $it$ times the adjacency matrix of the path. The mixing matrix takes the squared modulus of each entry. The eigenvalues are $2\cos(\pi r/q)$ for one-based mode labels $1\le r<q$. The parity test uses integer subtraction and includes both orders of each pair and zero gaps.

[MomentTest](A60/MomentTest.lean) recovers the cosine moments from the uniform matrix by testing it against two cosine vectors. [BorelLaw](A60/BorelLaw.lean) integrates the spectral expansion for an arbitrary probability measure and proves necessity. It also converts the finite sampling law into a sum of point masses.

[Existence](A60/Existence.lean) proves `A60.mixing_of_noCollision` for every $N\ge 2$. The conclusion `SmallLaw N` specifies the time support, strictly positive weights with sum one, and the required average of the matrix exponential for every ordered vertex pair. The proof also gives `A60.admissible_mixing`, with the divisibility criterion as input.

[ThirtyThree](A60/ThirtyThree.lean) covers all admissible multiples of 3. [EvenBound](A60/EvenBound.lean) proves `even_valid` for even $q$. [Existence](A60/Existence.lean) completes the odd case including every multiple of 35. [SignedGrid](A60/SignedGrid.lean) connects the reflection and counting arguments to the actual path frequencies. The examples include $P_{67}$, $P_{69}$, $P_{109}$, $P_{139}$ and $P_{174}$.

## How the proof fits together

[Goals](A60/Goals.lean) states the arithmetic step as a goal at that point in the proof. [Existence](A60/Existence.lean) discharges it with `A60.arithmetic`, a proof of the following proposition.

```lean
def ArithmeticGoal : Prop :=
  ∀ N : ℕ, Admissible (N+1) → Checks.Valid N
```

The theorems `uniform_of_arithmetic` and `smallLaw_of_arithmetic` take a proof of it as an explicit argument. In [Support](A60/Support.lean), `noCollision_suffices` combines that proof with `NoCollision.admissible`, which rules out the forbidden moduli by explicit trigonometric identities. [Existence](A60/Existence.lean) supplies the proof, so the main theorems have no arithmetic assumption. For a single size, `Checks.uniform_of_valid` only needs `Checks.Valid N`. The conditions in `RationalChecks` are nonzero frequencies, distinctness up to sign, a positive total and a strict bound on mass plus absolute errors. Frequencies are checked by division of integer polynomials by a cyclotomic polynomial. The remaining computations use rational numbers.

| Part | Lean files and checked results |
| --- | --- |
| Path dynamics | [PathWalk](A60/PathWalk.lean) expands the actual matrix exponential in sine modes and proves that the desired moments imply uniform mixing on every ordered pair. |
| Finite sampling | [CosineQuadrature](A60/CosineQuadrature.lean) and [Sampling](A60/Sampling.lean) turn constant terms into finite averages at positive times. |
| Correcting the moments | [Certificate](A60/Certificate.lean) proves the positive correction and the product formula for disjoint frequency groups. [Bands](A60/Bands.lean) proves disjointness for even $q$. |
| Arithmetic | [Arithmetic](A60/Arithmetic.lean) proves the coefficient shift rules, positivity of the squared weights and conversion to a certificate. [Requests](A60/Requests.lean) verifies the indexing and count of the moment tests. [Goals](A60/Goals.lean) specifies the actual mode labels, including the five extra triples at $q=33$. |
| Short relations | [CyclotomicGrid](A60/CyclotomicGrid.lean) proves prime slicing and splitting over repeated prime factors. [Grid](A60/Grid.lean) applies them to short relations. [Short](A60/Short.lean) bounds the exceptional prime and triple shifts. [Folded](A60/Folded.lean) computes the finite tables by kernel reduction. [SmallGrid](A60/SmallGrid.lean) relates the 5-by-7 equations to these tables and classifies the ordinary grid. |
| Inequalities | [EvenBound](A60/EvenBound.lean), [TripleLaw](A60/TripleLaw.lean) and [Existence](A60/Existence.lean) prove the final bounds by rational estimates. [Tail](A60/Tail.lean) also proves the four polynomial inequalities in the original manuscript. |
| Support bound | [Support](A60/Support.lean) indexes gaps up to reversal and interchange. `UniformLaw.compress` preserves the whole time-averaged matrix while reducing the number of times by Carathéodory's theorem. |
| Obstructions | [Support](A60/Support.lean) constructs opposite-parity equal gaps at multiples of 6 starting at 12, and at multiples of 15 or 21. |

### How the orbital count enters

For a shell of principal quantum number $m$, ignoring spin, there are $2i+1$ orbitals at angular momentum $i$ for $0\le i<m$. For a path of $N=2m+\ell$ sites with $\ell$ equal to 0 or 1, sort each pair of mode labels and identify it with its reflection. A representative with first label $m-i$ can have second label from $m-i+1$ to $m+i+1+\ell$. That gives $2i+1+\ell$ choices. The same induction gives $m^2+m\ell=\lfloor N^2/4\rfloor$. Further coincidences of energies can still occur, so this counts test coordinates. The path proof needs no Coulomb physics and imports no hydrogen module.

## Lean proof checklist

- [x] Prove an unconditional path law for $N\ge 2$ with $\gcd(N+1,210)=1$. [Large](A60/Large.lean) proves `coprime_210_law`, including repeated factors and the stated support bound.
- [x] Check the polynomial values of the walk coefficients on the required shapes in [Table](A60/Table.lean) and [Values](A60/Values.lean).
- [x] [Triples](A60/Triples.lean) and [Lines](A60/Lines.lean) prove the triple correction, total error, and the path law for $q=6t+3$ with $t>0$ when every prime factor other than 3 is at least 23. This includes $P_{68}$ and $P_{80}$.
- [x] Establish the analogous path law for odd multiples of 7 when every other prime factor is at least 23, including $P_{48}$.
- [x] [Even](A60/Even.lean) proves the case with no factors of 3, 5 or 7 for $N\ge9$. For this case Lean uses $g=2$ in both bands. It proves a positive margin for every band size at least two.
- [x] [Base](A60/Base.lean) covers empty and one-element bands, twice a prime, and all admissible paths up to 18 vertices. Its `coprime_law` includes all $N\ge2$ with $\gcd(N+1,105)=1$.
- [x] [Fives](A60/Fives.lean) bounds each moment error by 576 using divisibility of joint pattern counts. This proves the law for all odd multiples of 5 with other prime factors at least 23, including $P_{24}$.
- [x] [Joint](A60/Joint.lean) proves joint divisibility in signed bands and [Seven](A60/Seven.lean) proves the path law when $q$ is even and divisible by 7 and each other odd prime factor is at least 23. The proof includes doubled modes and uses $g=4$ in the nonempty seven-line case.
- [x] Prove the correction vanishes for all relations of weight at least seven and all unit-support relations of weight five.
- [x] [Pentads](A60/Pentads.lean) constructs disjoint five-term relations and proves an exact reduction to multipliers of total absolute value at most two in even moduli with only 5 among odd primes below 23.
- [x] [Heavy](A60/Heavy.lean) proves the joint error estimate for their weight-ten part by separating two different blocks from a doubled block.
- [x] [Light](A60/Light.lean) sums the signed weight-five part and [PentadMargin](A60/PentadMargin.lean) proves both band inequalities, including $P_{19}$ and $P_{49}$.
- [x] Combine the verified families and isolate the remaining interactions. [Interaction](A60/Interaction.lean) proves `arithmetic_iff_remaining`.
- [x] [Deviation](A60/Deviation.lean) proves the weight and signed sum restrictions and extends the triples proof to include 17 and 19. The example `path50` covers the 51 modulus.
- [x] [Stripes](A60/Stripes.lean) proves `decompose_rule` and `odd_decompose`. When there is one odd prime below 11, the exception to periodicity has a single prime line. Reflection fixes its position for odd moduli. At charge two, `positive_anomaly` leaves 11 or 13 for triples and 11 for fives or sevens.
- [x] [TripleCounts](A60/TripleCounts.lean) assigns every exception to one triple or an unordered pair of triples. [TripleCost](A60/TripleCost.lean) bounds the contribution to all sum moments, including doubles.
- [x] [TripleLaw](A60/TripleLaw.lean) proves `triple_tail` for $q=6t+3$ with $t\ge4$ and $t\ne5$ when 5 and 7 are excluded. This includes $P_{38}$.
- [x] [ThirtyThree](A60/ThirtyThree.lean) verifies the five added squares at $q=33$. The signed sum contributes 581,760 and the remaining five terms contribute at most 86,400, below the available 697,376. The theorem `three_law` completes the case $3\mid q$ for all admissible paths.
- [x] [OddLines](A60/OddLines.lean) proves the law for odd moduli divisible by exactly one of 5 and 7, including repeated factors and the case $q=55$.
- [x] [ThirtyFive](A60/ThirtyFive.lean) resolves the folded symmetric grid at $q=35$. Its five-coordinate count gives six nonzero relations of charge zero and seven of charge two.
- [x] [Loss](A60/Loss.lean) proves the joint mass and moment bounds for signed relations of weights 5, 7, 8, 9 and 10. The weight-ten bound allows repeated entries.
- [x] [Seventy](A60/Seventy.lean) checks both folded grids at $q=70$ with 72 and 52 short patterns. For the six signed weight-five relations in the second group the exact cost including mass is 191,158,560. This gives `path69` and `through_108`.
- [x] [Census](A60/Census.lean) proves the product rule for short-relation counts. [Ordinary](A60/Ordinary.lean) proves the ordinary-grid estimates for all required orders, including mixed 5 and 7 and repeated factors.
- [x] [Reflection](A60/Reflection.lean) proves reconstruction and weight splitting for pairs of opposite slices. [Pinned](A60/Pinned.lean) proves the shape and uniqueness of odd-weight relations through the origin up to weight 11, with the reduced cutoff when 11 divides the order.
- [x] [Exceptional](A60/Exceptional.lean) counts the exceptions where a prime of order at least 11 has nonzero common slice evaluation.
- [x] [FoldedCount](A60/FoldedCount.lean) completes the joint 5 and 7 grid induction.
- [x] Bound contributions for the remaining even bands where several small primes interact.
- [x] Derive the integer walk operators from the actual recipe coefficients. [Words](A60/Words.lean) proves the radius-ten truncation for a test of weight at most two, the restriction to charges 0 and ±2 for the odd seed, and the normalization for balanced signed walks.
- [x] Prove a recurrence for the coefficient for an arbitrary multiset of nonzero absolute coordinates. [Profiles](A60/Profiles.lean) proves `step_walks`, `odd_value` and `even_value` for any finite set of coordinates.
- [x] Identify the actual mode lists with the ordinary, symmetric and skew grids for general $q$. Prove the exhaustive relation counts and the charge restrictions across all blocks.
- [x] Derive the coefficient and error formulas for the specified weights, including the bounds on each relation's contribution. The final proof uses direct rational inequalities for the resulting bounds.
- [x] Certify the small cases, including $q=33$, in Lean and combine the finite and infinite ranges into `ArithmeticGoal`.
- [x] Prove necessity of the cosine moments for arbitrary Borel time laws and convert a finite law to a Borel law.
- [x] Build the unconditional equivalence and divisibility classification in [Classification](A60/Classification.lean).
- [x] Audit axiom dependencies, including the parity criterion, divisibility criterion and support bound.
- [x] Check the Mathlib formulation in [Statement.lean](Statement.lean) and audit the axioms of `checked_path_statement`.
- [x] Replay all 61 A60 library modules in the Lean kernel.

## Reading the paper alongside Lean

The [revised paper](output/pdf/A60.pdf) follows the formal proof. It uses one-based labels, so the label of `i : Fin N` is `i.val + 1`. The [companion paper](four-prime/output/pdf/A60.pdf) gives the separate phase argument proved in [FourPrime](A60/FourPrime.lean).

| Pages | Argument | Lean sources |
| --- | --- | --- |
| 1–2 | The classification, the two cosine tests and the forbidden moduli | [Classification](A60/Classification.lean), [MomentTest](A60/MomentTest.lean), [BorelLaw](A60/BorelLaw.lean), [Support](A60/Support.lean) |
| 3–4 | Reduced moments, half-period shifts, positive weights and support | [Goals](A60/Goals.lean), [CosineQuadrature](A60/CosineQuadrature.lean), [Certificate](A60/Certificate.lean), [Support](A60/Support.lean) |
| 5–8 | Cyclotomic grids, short relations and triple counts | [Grid](A60/Grid.lean), [FoldedCount](A60/FoldedCount.lean), [Census](A60/Census.lean), [TripleCounts](A60/TripleCounts.lean) |
| 9–10 | Signed walks, squared weights and costs | [Profiles](A60/Profiles.lean), [Values](A60/Values.lean), [Loss](A60/Loss.lean) |
| 11–13 | Even moduli, including $q=70$ and isolated lines of length 5 or 7 | [EvenBound](A60/EvenBound.lean), [Seventy](A60/Seventy.lean), [Seven](A60/Seven.lean), [PentadMargin](A60/PentadMargin.lean) |
| 14 | Odd moduli coprime to 3, including $q=35$ | [OddLines](A60/OddLines.lean), [ThirtyFive](A60/ThirtyFive.lean), [Existence](A60/Existence.lean) |
| 15–16 | The triple correction, $q=33$ and the final arithmetic proof | [Triples](A60/Triples.lean), [TripleLaw](A60/TripleLaw.lean), [ThirtyThree](A60/ThirtyThree.lean), [Existence](A60/Existence.lean) |

The catalogue links to the [16 December manuscript at `df9d5d9`](https://github.com/Kuprel/oqm-60/blob/df9d5d993db363c83a0f813be2e1c654da42c686/output/pdf/A60.pdf). The comments in [Tail](A60/Tail.lean) refer to equations (9)–(11) in that version. The Python checks below reproduce its finite computations and polynomial bounds. For example, at $q=33$ the direct calculation gives slack 114,176. The revised paper follows Lean in bounding the five repeated pairs separately, which certifies slack of at least $697{,}376-581{,}760-86{,}400=29{,}216$. The Lean proof is independent of the Python output.

## Reproduction

The two exact arithmetic checks use Python 3.9 or newer and the standard library. Run from the project root with assertions enabled.

```sh
python3 check.py --all
python3 crosscheck.py
```

[check.py](check.py) enumerates the short relations by their grid type, computes coefficients with truncated exponential series and checks positive slack in 122 finite groups. It also computes four shifted polynomial certificates. The finite groups consist of 26 odd moduli and 48 groups for each even-modulus flag. Very small groups with fewer than two representatives are handled separately in the paper.

[crosscheck.py](crosscheck.py) constructs the actual cyclotomic columns and solves the rational linear equations directly. It enumerates integral solutions of weight at most ten. A signed-step recurrence recomputes coefficients, using the original frequency labels to check the correction terms, including $q=33$. The two calculations must agree on the number of relevant relations, scale, mass, cost and slack for every finite group.

With [Elan](https://github.com/leanprover/elan) available, use the pinned Lean and Mathlib 4.33.0 environment.

```sh
lake exe cache get
./verify.sh
```

The script runs both Python checks and builds the A60 library. It then runs `lake env lean Statement.lean` to check the formulation in Mathlib terms. Look for `Checking Statement.lean` in the [log](output/verification.txt) to see the axioms of `checked_path_statement`. The script checks this theorem and the 272 declarations in [Audit.lean](Audit.lean) against the same list of permitted axioms (`propext`, `Classical.choice` and `Quot.sound`). The audit also checks every library declaration, including private helpers, and rejects new axioms. A missing module, missing report or unexpected axiom fails the run.

Finally, `lake env leanchecker -v A60` replays the library in a separate process. The script checks that the replay covers exactly the 61 modules in `A60.lean` and `A60/*.lean`. Lean checks `Statement.lean` and `Audit.lean` separately as clients of the library.

To rebuild the article, install Tectonic and uv, then run `uv run render.py`. The PDF is written to `output/pdf/A60.pdf`.

## Attribution

The article discusses [Kang's spectral moment conditions](https://arxiv.org/abs/2609.14463), [Viren's classification](https://arxiv.org/abs/2612.12347v2) and the prior phase-law construction. [NOTICE](NOTICE) identifies the Apache-licensed upstream Lean material and the changes to it. Original code is under [MIT](LICENSE). The article and its typesetting source are separate from the code licenses.
