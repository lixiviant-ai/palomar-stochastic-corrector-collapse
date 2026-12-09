"""Write Challenge.lean from the definitions of the proof library.

The definitions are copied character for character from
`StochasticCorrector/Defs.lean`; the theorem statements are listed below, each
with a `sorry` body. Every statement is proved, with the identical statement,
in the library `StochasticCorrector` (namespace `StochasticCorrectorProofs`),
and `generate_solution.py` turns this file into `Solution.lean`.

    python scripts/generate_challenge.py
"""
from __future__ import annotations
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
TITLE = "The stochastic corrector collapses at large copy number below the Eigen threshold qσ = 1"

HEADER = f'''module

public import Mathlib

/-!
# {TITLE}

This file is the statement-only specification that accompanies the paper
*{TITLE}*.
It contains definitions and theorem statements and no proofs:
every theorem body is `sorry` here and is proved, with the identical
statement, in `Solution.lean`.

The model. A protocell holds `nᵢ` copies of each of `g` genes and `u` parasites. Molecules are
added one at a time by a pure-birth chain with reaction rates `rate x s`; at `N` molecules the
cell divides, every molecule going to a given daughter by an independent fair coin. A newborn is
viable if it holds every gene. The Laplace-discounted renewal operator `T(r)` is a
finite matrix over viable newborns; its spectral radius `specRad` is the largest modulus of a
complex eigenvalue. The paper models growth by an Euler–Lotka root `r*`, when one exists, satisfying
`specRad T(r*) = 1`, so a theorem `specRad T(r) < 1` for every `r` in a range excludes `r*` from
that range. Rates are measured against `r₀ = 1/g`, the balanced parasite-free
benchmark for the three named laws, so `g r = r/r₀`. In the
stochastic-corrector kinetics gene `i` is copied at rate `Φ nᵢ^{{1-θ}} n̄^θ`, faithfully with
probability `q` and otherwise into a parasite, and parasites are copied at rate `Φ u/σ`.

The sections follow the paper.

* *Universal assortment floor* (Theorem 1): for every nonnegative chemistry, division at
  `N = 2gM` and `4^M ≤ g` give `specRad T(r) < 1` for every `r ≥ 0`, including `r = 0` (no
  washout); the Collatz–Wielandt bound.
* *Matched kinetics and cooperation laws*: `∑ᵢ nᵢ^{{1-θ}} n̄^θ ≤ G`, and the geometric, harmonic and
  minimum cooperation laws are admissible.
* *Quantitative collapse* (Theorem 3): fix `0 < q < 1`, `σ > 0` and `qσ < 1`. For `g ≥ 1`,
  `θ ∈ [0,1]` and any admissible law, `ρ(T(r)) < 1` if `N = 2gM ≥ 726 β³ ln N` and
  `g r ≥ 324 β³ ln N/(σ₋ N)`, where `σ₋ = min(σ,1)` and `β = ⌈2/(1 - max(q,qσ))⌉`.
  For each `ε > 0` one cutoff on `N` excludes all roots with `g r ≥ ε`, uniformly in
  `g, M, θ` and the law.
* *Eigen plateau* (Proposition 5): take `σ > 0`. Solutions of the fluid gene-fraction ODE
  on nonnegative times tend to `f* = (qσ - 1)/(σ - 1)` for `0 < q ≤ 1`, `qσ > 1` and
  `f(0) ∈ (0,1]`, and to zero for `0 ≤ q < 1`, `qσ < 1` and `f(0) ∈ [0,1]`.
* *Linkage and slow parasites* (Proposition 8, Corollary 10): at `R > 0` and `0 ≤ q ≤ 1`
  the supplied chromosome renewal equation has nonnegative root `r = q^g R`.
  For `0 < q < 1` and `qσ > 1` the plateau formula `q f*` exceeds `q^g` iff `σ > σ*(g,q)`
  for `g ≥ 3`, and is strictly smaller at `g = 2`. For fixed `0 < q < 1`, `σ* → 1/q`.
* *Hypercycles* (Theorems 11, 12): in the bulk model with `c > 0`, `q < 1` and `0 < σ ≤ 1`,
  positive solutions on `t ≥ 0` with parasite shares at most one admit no eventual common
  positive lower bound on member shares. For the elementary hypercycle with `g ≤ 4`, positive
  simplex solutions on the real line have nondecreasing `V = ∑ ln xᵢ` and `xᵢ(t) ≥ ∏ⱼ xⱼ(0)`
  for `t ≥ 0`. For `g ≥ 5` some interior point has negative drift and the centre has a linearly
  unstable tangent mode. Uniform permanence for all dimensions is classical and outside Lean.

What is *not* stated here: root existence or identification with lineage growth, the heuristic of Remark 4;
the fluid limit `M → ∞` itself and its interchange with the renewal root (only the fluid ODE is
stated); the ceiling laws; the Collatz–Wielandt certificates of Theorem 6, which are computed in
floating point; the numerical propositions (segmentation versus linkage, cell hypercycle,
laboratory units, share-drift thresholds) and every number obtained by exact kernel computation
or simulation; the extinction of a lineage whose renewal operator has spectral radius below one.
-/

@[expose] public section

noncomputable section

namespace OriginOfLife.StochasticCorrector

open Finset Filter Topology
'''

THEOREMS = r'''
/-! ## Universal assortment floor -/

/-- A daughter of a mother holding `mᵢ` copies of gene `i` receives every gene with probability
`∏ᵢ (1 - 2^{-mᵢ})`. If the mother holds at most `2gM` genes, this is at most its value
`(1 - 2^{-2M})^g` at equal shares `mᵢ = 2M`. -/
theorem viable_prob_le {g M : ℕ} (hg : 0 < g) (m : Fin g → ℕ) (hm : ∑ i, m i ≤ 2 * g * M) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ m i) ≤ (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  sorry

/-- **Universal floor, row form.** For every nonnegative chemistry and every `r ≥ 0`, each row sum
of the renewal operator for division at `N = 2gM` is at most `2 (1 - 2^{-2M})^g`. -/
theorem renewal_rowsum_le {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (x : State g (2 * g * M)) :
    ∑ x', renewal rate (2 * g * M) r x x' ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  sorry

/-- **Theorem 1 (universal assortment floor).** For every nonnegative chemistry and every `r ≥ 0`,
including `r = 0`, `specRad T(r) < 1` when `4^M ≤ g`, since then
`2 (1 - 4^{-M})^g ≤ 2 (1 - 1/g)^g < 1`. -/
theorem floor_specRad_lt_one {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (h4 : 4 ^ M ≤ g) :
    specRad (renewal rate (2 * g * M) r) < 1 := by
  sorry

/-- For a finite nonnegative real square matrix `A`, a strictly positive vector `v` and
`c ≥ 0`, the componentwise inequality `Av ≤ cv` implies `ρ(A) ≤ c` (Collatz–Wielandt bound). -/
theorem specRad_le_of_test {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ} (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 ≤ c)
    (hAv : ∀ i, ∑ j, A i j * v j ≤ c * v i) : specRad A ≤ c := by
  sorry

/-! ## Matched kinetics and cooperation laws -/

/-- Normalised sublinear kinetics never copy genes faster in total than linear kinetics:
`W = ∑ᵢ nᵢ^{1-θ} n̄^θ ≤ G` for `θ ∈ [0,1]`. -/
theorem sum_geneWeight_le {g : ℕ} (hg : 0 < g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Comp g) :
    ∑ i, geneWeight θ x i ≤ geneTotal x := by
  sorry

/-- The geometric-mean cooperation law is admissible. -/
theorem geometricCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (geometricCoop (g := g)) := by
  sorry

/-- The harmonic-mean cooperation law is admissible. -/
theorem harmonicCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (harmonicCoop (g := g)) := by
  sorry

/-- The minimum cooperation law is admissible. -/
theorem minimumCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (minimumCoop (g := g)) := by
  sorry

/-! ## Quantitative collapse below the Eigen threshold -/

/-- **Theorem 3 (quantitative collapse).** For `0 < q < 1`, `σ > 0` with `qσ < 1`, every
`θ ∈ [0,1]` and every admissible cooperation law, `specRad T(r) < 1` once `2gM ≥ 726 β³ ln(2gM)`
and `g r ≥ 324 β³ ln(2gM)/(σ₋ 2gM)`, where `σ₋ = min(σ, 1)`. So every Euler–Lotka root `r*`
satisfies `g r* < 324 β³ ln(2gM)/(σ₋ 2gM)`. The size condition holds for all large `M`, since
`ln N / N → 0`; at `M = 0` it holds trivially and the statement is vacuous (no newborn is viable).
`q < 1` is needed: at `q = 1` gene copying introduces no errors and `β = ⌈2/0⌉₊ = 0`. -/
theorem collapse_specRad_lt_one {g : ℕ} (hg : 0 < g) {θ q σ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1) {coop : Comp g → ℝ}
    (hcoop : CoopAdmissible coop) (M : ℕ)
    (hM : 726 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) ≤ 2 * g * M) {r : ℝ}
    (hr : 324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) / (min σ 1 * (2 * g * M)) ≤
      g * r) :
    specRad (renewal (scmRate θ q σ coop) (2 * g * M) r) < 1 := by
  sorry

/-- For `0 < q < 1`, `σ > 0` and `qσ < 1`, the numerical coefficient bound in Theorem 3 is
`324 β³ ln(2gM)/(σ₋ 2gM) ≤ 4400 ln(2gM)/(σ₋ (1 - q̃)³ g M)`. Interpret the ratios for `gM > 0`. -/
theorem collapse_rate_le {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    (g M : ℕ) :
    324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) / (min σ 1 * (2 * g * M)) ≤
      4400 * Real.log (2 * g * M) / (min σ 1 * (1 - qEff q σ) ^ 3 * (g * M)) := by
  sorry

/-- **Uniform collapse (Theorem 3, consequence).** Fix `0 < q < 1` and `σ > 0` with
`qσ < 1`. For every `ε > 0` a single cutoff on `N = 2gM` works for all positive gene
counts, exponents in `[0,1]` and admissible cooperation laws. At and above the cutoff,
every discount with `g r ≥ ε` gives spectral radius below one. Hence any nonnegative
renewal root, if it exists, satisfies `0 ≤ g r* < ε`. -/
theorem collapse_uniform {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ)
    (hqσ : q * σ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (g M : ℕ), 0 < g → N₀ ≤ 2 * g * M →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ coop : Comp g → ℝ, CoopAdmissible coop →
      ∀ r : ℝ, ε ≤ g * r →
        specRad (renewal (scmRate θ q σ coop) (2 * g * M) r) < 1 := by
  sorry

/-! ## The Eigen plateau: fluid dynamics -/

/-- For `σ > 1` the algebraic identity `h((qσ - 1)/(σ - 1)) = q` holds. The plateau
lies in `(0,1]` in the physical regime `0 < q ≤ 1` and `qσ > 1`. -/
theorem fluidH_plateau {q σ : ℝ} (hσ1 : 1 < σ) : fluidH σ (fluidPlateau q σ) = q := by
  sorry

/-- **Proposition 5, above threshold.** For `0 < q ≤ 1` and `qσ > 1`, every solution of the
fluid ODE on `s ≥ 0` with `0 < f(0) ≤ 1` tends to `(qσ - 1)/(σ - 1)` as `s → ∞`. -/
theorem fluid_tendsto_plateau {q σ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hqσ : 1 < q * σ)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 < f 0)
    (hf1 : f 0 ≤ 1) : Tendsto f atTop (𝓝 (fluidPlateau q σ)) := by
  sorry

/-- **Proposition 5, below threshold.** For `0 ≤ q < 1`, `σ > 0` and `qσ < 1`, every
solution of the fluid ODE on `s ≥ 0` with `0 ≤ f(0) ≤ 1` tends to zero as `s → ∞`. -/
theorem fluid_tendsto_zero {q σ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 ≤ f 0)
    (hf1 : f 0 ≤ 1) : Tendsto f atTop (𝓝 0) := by
  sorry

/-! ## The linked chromosome and slow parasites -/

/-- **Proposition 8.** For `R > 0` and `r ≥ 0` the supplied checkpointed chromosome equation
`(1 + q^g) R/(R + r) = 1` is equivalent to `r = q^g R`. The model takes `q^g` as the probability
of faithful copying at all `g` independent sites of common fidelity `q ∈ [0,1]`. The equation
is an input and the algebraic equivalence holds for arbitrary real `q`. -/
theorem linkage_root {q R r : ℝ} (g : ℕ) (hR : 0 < R) (hr : 0 ≤ r) :
    (1 + q ^ g) * R / (R + r) = 1 ↔ r = q ^ g * R := by
  sorry

/-- For rate `R > 0` and discount `r ≥ 0` the Laplace transform of an exponential holding
time is `R/(R+r)`. -/
theorem laplace_exp_holding {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ t in Set.Ioi (0 : ℝ), R * Real.exp (-R * t) * Real.exp (-r * t) = R / (R + r) := by
  sorry

/-- **Corollary 10.** For `g ≥ 3`, `0 < q < 1` and `qσ > 1`, comparing the two formulas
gives `q f* > q^g` exactly when `σ > σ*(g,q)`. Identifying `q f*` with a limiting renewal
rate is outside this result. -/
theorem slow_parasites_iff {g : ℕ} (hg : 3 ≤ g) {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqσ : 1 < q * σ) : q ^ g < q * fluidPlateau q σ ↔ sigmaStar g q < σ := by
  sorry

/-- For `g = 2`, `0 < q < 1` and `qσ > 1` the plateau formula satisfies `q f* < q²`. -/
theorem slow_parasites_g2 {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqσ : 1 < q * σ) :
    q * fluidPlateau q σ < q ^ 2 := by
  sorry

/-- For each fixed `0 < q < 1` the slow-parasite threshold `σ*(g,q)` tends to `1/q` as
the gene count `g` tends to infinity. -/
theorem sigmaStar_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun g : ℕ => sigmaStar g q) atTop (𝓝 (1 / q)) := by
  sorry

/-! ## Stochastic corrector versus hypercycle -/

/-- At a time when the bulk equations hold with `x,u > 0`, predecessor `y ≥ 0`, `c ≥ 0`,
`q ≤ 1` and `0 < σ ≤ 1`, the derivative of `ln u - ln x` is at least `c (1-q) y`.
The common dilution term cancels. -/
theorem bulk_log_ratio_deriv_ge {c q σ : ℝ} {x y u Ψ : ℝ → ℝ} {t : ℝ}
    (hc : 0 ≤ c) (hq1 : q ≤ 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hx : 0 < x t) (hy : 0 ≤ y t) (hu : 0 < u t)
    (hx' : HasDerivAt x (c * q * y t * x t - Ψ t * x t) t)
    (hu' : HasDerivAt u (c / σ * y t * u t + c * (1 - q) * y t * x t - Ψ t * u t) t) :
    ∃ L', HasDerivAt (fun s => Real.log (u s / x s)) L' t ∧ c * (1 - q) * y t ≤ L' := by
  sorry

/-- **Theorem 11.** For `g ≥ 1`, `c > 0`, `q < 1` and `0 < σ ≤ 1`, consider solutions of
the bulk equations on `t ≥ 0` with arbitrary common dilution, `xᵢ(t) > 0` and `0 < uᵢ(t) ≤ 1`
for every member and time. For each `δ > 0` there is no time from which every member
share stays at least `δ`. -/
theorem bulk_not_permanent {g : ℕ} [NeZero g] {c q σ δ : ℝ} (hc : 0 < c) (hq1 : q < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ) {x u : Fin g → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hx : ∀ i t, 0 ≤ t → 0 < x i t) (hu : ∀ i t, 0 ≤ t → 0 < u i t)
    (hu1 : ∀ i t, 0 ≤ t → u i t ≤ 1)
    (hx' : ∀ i t, 0 ≤ t → HasDerivAt (x i) (c * q * x (hcPred i) t * x i t - Ψ t * x i t) t)
    (hu' : ∀ i t, 0 ≤ t → HasDerivAt (u i)
      (c / σ * x (hcPred i) t * u i t + c * (1 - q) * x (hcPred i) t * x i t - Ψ t * u i t) t) :
    ¬ ∃ T, ∀ i t, T ≤ t → δ ≤ x i t := by
  sorry

/-- **Theorem 12 (dimension threshold), `g ≤ 4`.** On the simplex the drift `1 - g φ` of
`V = ∑ ln xᵢ` is nonnegative. -/
theorem hc_drift_nonneg {g : ℕ} (hg : g ≤ 4) {x : Fin g → ℝ} (hsum : ∑ i, x i = 1) :
    0 ≤ 1 - g * hcPhi x := by
  sorry

/-- For `g ≤ 4`, along every elementary hypercycle solution with positive coordinates
summing to one at every real time, `V = ∑ᵢ ln xᵢ` is nondecreasing. -/
theorem hc_logprod_mono {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) :
    Monotone (fun t => ∑ i, Real.log (x t i)) := by
  sorry

/-- For `g ≤ 4`, on a positive elementary hypercycle solution in the simplex defined for
all real times, `xᵢ(t) ≥ ∏ⱼ xⱼ(0)` for every `t ≥ 0` and member `i`. The bound depends on
the initial condition. -/
theorem hc_persistent {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin g) : ∏ j, x 0 j ≤ x t i := by
  sorry

/-- **Theorem 12, `g ≥ 5`.** The drift `1 - g φ` of `V = ∑ ln xᵢ` is negative at an interior point of
the simplex. -/
theorem hc_drift_neg_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    ∃ x : Fin g → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧ 1 - g * hcPhi x < 0 := by
  sorry

/-- For `g ≥ 2`, the derivative of component `i` of the elementary field at the centre
along coordinate `j` of the ambient space is `hcJac g i j`. -/
theorem hc_jacobian_hasDeriv {g : ℕ} (hg : 2 ≤ g) (i j : Fin g) :
    HasDerivAt (fun s : ℝ => hcField (fun k => 1 / (g : ℝ) + s * (if k = j then 1 else 0)) i)
      (hcJac g i j) 0 := by
  sorry

/-- **Theorem 12, `g ≥ 5`: linear instability.** `(ζʲ)ⱼ`, `ζ = e^{2πi/g}`, is an eigenvector of the
Jacobian at the centre with eigenvalue `ζ⁻¹/g = e^{-2πi/g}/g`; its entries sum to `0`, so it is
tangent to the simplex; and the eigenvalue has positive real part `cos(2π/g)/g`. This is linear
instability only: the eigenvalues `ζ^{-k}/g` with `k` near `g/2` have negative real part (not
stated here), so the centre is not a repeller. -/
theorem hc_unstable_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    (∀ i, ∑ j, (hcJac g i j : ℂ) * hcRoot g ^ (j : ℕ) =
      ((hcRoot g)⁻¹ / g) * hcRoot g ^ (i : ℕ)) ∧ ∑ j : Fin g, hcRoot g ^ (j : ℕ) = 0 ∧
      0 < ((hcRoot g)⁻¹ / g).re := by
  sorry

end OriginOfLife.StochasticCorrector
'''


def main() -> None:
    defs = (PKG / "StochasticCorrector" / "Defs.lean").read_text(encoding="utf-8")
    start = defs.index("open Finset\n") + len("open Finset\n")
    end = defs.index("end StochasticCorrectorProofs")
    body = defs[start:end].rstrip("\n") + "\n"
    out = HEADER + body + THEOREMS
    (PKG / "Challenge.lean").write_text(out, encoding="utf-8", newline="\n")
    n = out.count(":= by\n  sorry\n")
    print(f"Challenge.lean written: {n} theorems, {out.count(chr(10))} lines, {len(out.encode())} bytes")


if __name__ == "__main__":
    main()
