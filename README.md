# The stochastic corrector collapses at large copy number below the Eigen threshold qσ = 1

This is the Lean 4 package that accompanies the paper *The stochastic corrector collapses at large copy number below the Eigen threshold qσ = 1*. It contains 27 theorems. Every theorem is stated in `Challenge.lean` and proved in `Solution.lean`, in the namespace `OriginOfLife.StochasticCorrector`.

How does the copy number of each gene constrain growth in Szathmáry and Demeter’s stochastic corrector (1987)? Zintzaras, Santos and Szathmáry (2002) compared its tolerance of copying errors with that of compartmentalized hypercycles in simulations. Here we bound the range of possible renewal rates, with a floor from random partition and a large-copy obstruction from copying errors.

A cell has `g ≥ 1` gene types, `nᵢ` copies of each and `u` parasites. It adds molecules one at a time and divides at `N = 2gM` molecules. Thus `M` sets a nominal newborn copy scale, while the actual counts vary. Each molecule goes to a given daughter by an independent fair coin. Only daughters containing all genes are viable. Gene copies are faithful with probability `q` and the relative copying time of parasites is `σ`.

For a newborn `x` and daughter `z`, the renewal matrix has entry `T(r)(x,z) = 2 ∑_y A(r)(x,y) P(y,z)` on viable states, with `A` the discounted cycle kernel and `P` binomial partition. The paper models growth by a root of `ρ(T(r*)) = 1`. Wherever `ρ(T(r)) < 1`, that discount cannot be a root. The benchmark `r₀ = 1/g` is the balanced parasite-free rate for the three named cooperation laws. We use it to measure relative rates `gr` for every admissible law.

The model enters the package literally. The cycle kernel is defined by its reaction-by-reaction recursion, binomial division by `∏ₛ C(yₛ, zₛ) 2^{-yₛ}`, the renewal operator as a finite matrix over viable newborns, and its spectral radius as the largest modulus of a complex eigenvalue.

## What is proved here, and what is not

| Section of `Challenge.lean` | Paper | Content |
|---|---|---|
| Universal assortment floor | Theorem 1 | For every nonnegative chemistry and every `r ≥ 0`, including `r = 0` (no washout), each row sum of `T(r)` is at most `2(1 − 2^{−2M})^g`, so `ρ(T(r)) < 1` when `4^M ≤ g`. The Collatz–Wielandt upper bound. That a lineage with `ρ(T(0)) < 1` dies out is standard branching-process theory and is not formalized. |
| Matched kinetics and cooperation laws | Section 2 | `∑ᵢ nᵢ^{1−θ} n̄^θ ≤ G` for `θ ∈ [0, 1]`; the geometric, harmonic and minimum cooperation laws satisfy `Φ ≥ 0` and `Φ n ≤ G/g`. |
| Quantitative collapse | Theorem 3 | For `0 < q < 1` and `σ > 0` with `qσ < 1`, every `θ ∈ [0, 1]` and every admissible cooperation law, `ρ(T(r)) < 1` once `2gM ≥ 726 β³ ln(2gM)` and `g r ≥ 324 β³ ln(2gM)/(σ₋ 2gM)`, with `β = ⌈2/(1 − q̃)⌉`, `q̃ = max(q, qσ)`, `σ₋ = min(σ, 1)`; and the explicit form `4.4·10³ ln(2gM)/(σ₋ (1 − q̃)³ g M)` of the rate. For each `ε > 0` one cutoff on `N` excludes all `gr ≥ ε`, uniformly over gene counts, exponents and admissible laws. Any nonnegative root, if it exists, therefore has `r*/r₀ = O(log N/N)`. At `q = 1` copying introduces no new errors and the collapse theorem does not apply. |
| The Eigen plateau | Proposition 5 | For `σ > 0`, every solution on nonnegative times of the fluid ODE `df/d ln n = f(q/h(f) − 1)`, `h(f) = f + (1 − f)/σ`, started in `(0, 1]` converges to `f* = (qσ − 1)/(σ − 1)` when `0 < q ≤ 1` and `qσ > 1`. Every solution started in `[0, 1]` converges to `0` when `0 ≤ q < 1` and `qσ < 1`. |
| Linkage and slow parasites | Proposition 8, Corollary 10 | For `R > 0`, `r ≥ 0` and `0 ≤ q ≤ 1` the chromosome's renewal equation `(1 + q^g)R/(R + r) = 1`, taken as the model of a cell that copies its chromosome once and divides, has the unique root `r = q^g R`; the Laplace transform of an exponential holding time. For `0 < q < 1` and `qσ > 1`, the closed-form plateau `q f*` exceeds `q^g` iff `σ > σ*(g, q)` (`g ≥ 3`), is strictly smaller at `g = 2`, and `σ* → 1/q`. These compare formulas; that `q f*` is the limit of `r*/r₀` is Proposition 5's derivation and exact computation. |
| Stochastic corrector versus hypercycle | Theorems 11, 12 | For `c > 0`, `0 < σ ≤ 1`, `q < 1` and arbitrary common dilution, no positive bulk solution on `t ≥ 0` with parasite shares bounded by one keeps every member above a fixed level `δ > 0` from some time on, so it is not permanent. For the elementary hypercycle with `g ≤ 4`, `V = ∑ ln xᵢ` is nondecreasing along every positive simplex solution on the real line, so for `t ≥ 0` each share is at least `∏ⱼ xⱼ(0)`. For `g ≥ 5` the drift of `V` is negative at some interior point, and `(ζʲ)` with `ζ = e^{2πi/g}`, a direction in the complexified tangent space, is an eigenvector of the Jacobian at the centre with eigenvalue `ζ⁻¹/g`, whose real part `cos(2π/g)/g` is positive. This is linear instability, not loss of permanence: the elementary hypercycle is classically permanent for every `g`. The loss of members in finite cells for `g ≥ 5` (Proposition 13) is numerical. |

The following are not formalized:

- existence of a renewal root or its identification with the lineage growth rate;
- the fluid limit `M → ∞` of Proposition 5 and its interchange with the renewal root. The fluid ODE is formalized, so Corollary 10 holds formally for the plateau formula;
- the ceiling laws (Section 4);
- the Collatz–Wielandt certificates of Theorem 6, which are computed in floating point. The bound they rest on, `specRad_le_of_test`, is formalized;
- Propositions 2, 7, 9 and 13 and the laboratory units, which are numerical, and the heuristic of Remark 4;
- uniform permanence of the elementary hypercycle for all `g` (classical) and the extinction of a lineage whose renewal operator has spectral radius below one (standard branching-process theory);
- every number obtained by exact kernel computation or simulation.

The paper marks each result as Lean, conventional proof or numerical. Appendix F of the paper maps every result to its declarations, and `formalization.yaml` records the same boundary statement by statement.

## Paper ↔ Lean

| Paper | Lean declarations |
|---|---|
| Model | `stepKernel`, `cycleKernel`, `splitProb`, `Viable`, `State`, `renewal`, `specRad`, `geneWeight`, `scmRate`, `CoopAdmissible`, `geometricCoop`, `harmonicCoop`, `minimumCoop`, `qEff`, `betaExp` |
| Theorem 1 | `viable_prob_le`, `renewal_rowsum_le`, `floor_specRad_lt_one`, `specRad_le_of_test` |
| Section 2 | `sum_geneWeight_le`, `geometricCoop_admissible`, `harmonicCoop_admissible`, `minimumCoop_admissible` |
| Theorem 3 | `collapse_specRad_lt_one`, `collapse_rate_le`, `collapse_uniform` |
| Proposition 5 | `fluidH`, `fluidField`, `fluidPlateau`, `fluidH_plateau`, `fluid_tendsto_plateau`, `fluid_tendsto_zero` |
| Proposition 8 | `linkage_root`, `laplace_exp_holding` |
| Corollary 10 | `sigmaStar`, `slow_parasites_iff`, `slow_parasites_g2`, `sigmaStar_tendsto` |
| Theorem 11 | `hcPred`, `bulk_log_ratio_deriv_ge`, `bulk_not_permanent` |
| Theorem 12 | `hcPhi`, `hcField`, `hcJac`, `hcRoot`, `hc_drift_nonneg`, `hc_logprod_mono`, `hc_persistent`, `hc_drift_neg_ge5`, `hc_jacobian_hasDeriv`, `hc_unstable_ge5` |

The proof library `StochasticCorrector` (namespace `StochasticCorrectorProofs`) has fifteen modules:

| Module | Content |
|---|---|
| `Defs.lean` | the definitions of `Challenge.lean` |
| `Spectral.lean` | Collatz–Wielandt upper bound for the spectral radius |
| `Kernel.lean` | the discounted cycle kernel: support, substochastic rows, a supermartingale principle, the washout discount |
| `Split.lean` | binomial division: viability probability, Chernoff bounds, rising-factorial moments |
| `Floor.lean` | the universal assortment floor (Theorem 1) |
| `Kinetics.lean` | `W ≤ G`, the gene probability of the next molecule, the total reaction rate |
| `CollapseBounds.lean` | analytic bounds for the test vector `R_β(G)/Q_α(n)` |
| `CollapseCore.lean` | one division and one cycle of the collapse argument |
| `CollapseNumerics.lean` | the numerical inequalities that follow from `726 β³ log N ≤ N` |
| `CollapseRows.lean` | row estimates for gene-rich and gene-poor mothers |
| `Collapse.lean` | Theorem 3 |
| `CoopLaws.lean` | admissibility of the three cooperation laws |
| `Fluid.lean` | barrier comparison, Lyapunov functions, the fluid dynamics of Proposition 5 |
| `Linkage.lean` | the linkage identity, the holding-time transform, Corollary 10 |
| `Hypercycle.lean` | Theorems 11 and 12 |

## Build and check

Use the release of Lean selected by `lean-toolchain` and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Challenge
python3 scripts/check_palomar_surface.py
```

The default build treats warnings as errors. The separate Challenge build emits one deliberate placeholder warning per statement. The surface checker compares theorem signatures and definitions and asks Lean to report each solution theorem's axiom dependencies, which are `propext`, `Classical.choice` and `Quot.sound`. To regenerate the Challenge file from the library's definitions, run `python3 scripts/generate_challenge.py`; to regenerate the Solution wrapper and `comparator.json`, run `python3 scripts/generate_solution.py`.

## Authorship and AI use

The author directed the work. Claude Opus 5.5 (Anthropic), working in Claude Code, developed the proofs, the Lean formalization, the simulations and the paper. Codex added the uniform corollary of Theorem 3 and revised the statement accounts and release files. No independent human statement review has taken place.
