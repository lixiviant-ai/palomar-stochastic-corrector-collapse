module

public import Mathlib

public import StochasticCorrector

/-!
# The stochastic corrector collapses at large copy number below the Eigen threshold qσ = 1

This file is the solution file that accompanies the paper
*The stochastic corrector collapses at large copy number below the Eigen threshold qσ = 1*.
Its definitions and statements are those of
`Challenge.lean`, character for character, and every theorem is proved.
The proofs live in the library `StochasticCorrector`.

The model. A protocell holds `nᵢ` copies of each of `g` genes and `u` parasites. Molecules are
added one at a time by a pure-birth chain with reaction rates `rate x s`; at `N` molecules the
cell divides, every molecule going to a given daughter by an independent fair coin. A newborn is
viable if it holds every gene. The Laplace-discounted renewal operator `T(r)` is a
finite matrix over viable newborns; its spectral radius `specRad` is the largest modulus of a
complex eigenvalue. The paper models growth by an Euler–Lotka root `r*`, when one exists, satisfying
`specRad T(r*) = 1`, so a theorem `specRad T(r) < 1` for every `r` in a range excludes `r*` from
that range. Rates are measured against `r₀ = 1/g`, the balanced parasite-free
benchmark for the three named laws, so `g r = r/r₀`. In the
stochastic-corrector kinetics gene `i` is copied at rate `Φ nᵢ^{1-θ} n̄^θ`, faithfully with
probability `q` and otherwise into a parasite, and parasites are copied at rate `Φ u/σ`.

The sections follow the paper.

* *Universal assortment floor* (Theorem 1): for every nonnegative chemistry, division at
  `N = 2gM` and `4^M ≤ g` give `specRad T(r) < 1` for every `r ≥ 0`, including `r = 0` (no
  washout); the Collatz–Wielandt bound.
* *Matched kinetics and cooperation laws*: `∑ᵢ nᵢ^{1-θ} n̄^θ ≤ G`, and the geometric, harmonic and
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

/-! ### Compositions and the cell chain -/

/-- Molecule species of a protocell with `g` genes: `some i` is gene `i`, `none` a parasite. -/
abbrev Species (g : ℕ) := Option (Fin g)

/-- A composition: the number of molecules of each species. -/
abbrev Comp (g : ℕ) := Species g → ℕ

/-- Total number of molecules `n = G + u`. -/
def total {g : ℕ} (x : Comp g) : ℕ := ∑ s, x s

/-- Number of gene molecules `G = ∑ᵢ nᵢ`. -/
def geneTotal {g : ℕ} (x : Comp g) : ℕ := ∑ i, x (some i)

/-- The composition after one molecule of species `s` has been added. -/
def addOne {g : ℕ} (x : Comp g) (s : Species g) : Comp g := Function.update x s (x s + 1)

/-- For nonnegative reaction rates and discount `r ≥ 0`, the kernel for `k` additions.
With zero steps this is the identity. With steps left, a state of total rate `Λ = 0` contributes
zero. Otherwise the next-species probability `rate x s / Λ` times the exponential holding-time
transform `Λ/(Λ+r)` gives the factor `rate x s / (Λ+r)`. -/
def stepKernel {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) :
    ℕ → Comp g → Comp g → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ s, rate x s / (∑ s', rate x s' + r) * stepKernel rate r k (addOne x s) y

/-- For `total x ≤ N`, nonnegative rates and `r ≥ 0`, the discounted cycle kernel `A(r)`
runs for `N - total x` additions. Its entry is the discounted mass of reaching `y` at division.
A path that stalls before reaching `N` contributes zero. -/
def cycleKernel {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ) (x y : Comp g) : ℝ :=
  stepKernel rate r (N - total x) x y

/-- Binomial division: each molecule of the mother `y` goes to a given daughter by an independent
fair coin, so the daughter receives composition `z` with probability `∏ₛ C(yₛ, zₛ) / 2^{yₛ}`. -/
def splitProb {g : ℕ} (y z : Comp g) : ℝ := ∏ s, ((y s).choose (z s) : ℝ) / 2 ^ (y s)

/-- A composition is viable if it holds at least one copy of every gene; otherwise the cell is
sterile. -/
def Viable {g : ℕ} (x : Comp g) : Prop := ∀ i : Fin g, 0 < x (some i)

instance {g : ℕ} (x : Comp g) : Decidable (Viable x) := by
  unfold Viable; infer_instance

/-- Newborn states of the renewal operator for division at `N` molecules: every count is at most
`N` (a newborn holds at most `N` molecules, so this loses nothing). -/
abbrev State (g N : ℕ) := Species g → Fin (N + 1)

/-- The composition of a state. -/
def State.comp {g N : ℕ} (x : State g N) : Comp g := fun s => (x s : ℕ)

/-- Renewal matrix with rows indexed by newborns and columns by daughters. For nonnegative
rates and `r ≥ 0` the entry is the expected discounted number of viable daughters of type `x'`,
`2 ∑ y, A(r)(x,y) splitProb(y,x')`. Nonviable states and states with total above `N` have zero
rows and columns (a mother of size `N` cannot produce a larger daughter). -/
def renewal {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ) :
    Matrix (State g N) (State g N) ℝ :=
  Matrix.of fun x x' =>
    if total x.comp ≤ N ∧ Viable x.comp ∧ Viable x'.comp then
      2 * ∑ y : State g N, cycleKernel rate N r x.comp y.comp * splitProb y.comp x'.comp
    else 0

/-- Spectral radius of a real square matrix: the largest modulus of a complex eigenvalue. -/
def specRad {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal

/-! ### Stochastic-corrector kinetics -/

/-- Copying weight `nᵢ^{1-θ} n̄^θ` of gene `i`, with `n̄ = G/g`. -/
def geneWeight {g : ℕ} (θ : ℝ) (x : Comp g) (i : Fin g) : ℝ :=
  (x (some i) : ℝ) ^ (1 - θ) * ((geneTotal x : ℝ) / g) ^ θ

/-- Stochastic-corrector reaction rates with kinetic exponent `θ`, copying fidelity `q`, parasite
slowness `σ` and cooperation factor `Φ = coop x`: gene `i` is copied at rate `Φ nᵢ^{1-θ} n̄^θ`,
faithfully with probability `q` and otherwise into a parasite; parasites are copied at rate
`Φ u / σ`. -/
def scmRate {g : ℕ} (θ q σ : ℝ) (coop : Comp g → ℝ) : Comp g → Species g → ℝ
  | x, some i => q * coop x * geneWeight θ x i
  | x, none => coop x * ((1 - q) * ∑ i, geneWeight θ x i + (x none : ℝ) / σ)

/-- A cooperation law `Φ` is admissible if `0 ≤ Φ(x)` and `Φ(x) · n ≤ G / g`, that is, `Φ` never
exceeds the mean copy number per gene, `n̄ = G/g`, divided by the total `n`. The geometric, harmonic
and minimum laws attain this bound, `Φ = 1/g`, in a balanced parasite-free cell. -/
def CoopAdmissible {g : ℕ} (coop : Comp g → ℝ) : Prop :=
  ∀ x : Comp g, 0 ≤ coop x ∧ coop x * (total x : ℝ) ≤ (geneTotal x : ℝ) / g

/-- Geometric-mean cooperation `Φ = (∏ᵢ nᵢ)^{1/g} / n`. -/
def geometricCoop {g : ℕ} (x : Comp g) : ℝ :=
  (∏ i, (x (some i) : ℝ)) ^ ((1 : ℝ) / g) / (total x : ℝ)

/-- Harmonic-mean cooperation `Φ = (g / ∑ᵢ 1/nᵢ) / n`, and `0` for a sterile composition. -/
def harmonicCoop {g : ℕ} (x : Comp g) : ℝ :=
  if Viable x then ((g : ℝ) / ∑ i, 1 / (x (some i) : ℝ)) / (total x : ℝ) else 0

/-- Minimum cooperation `Φ = minᵢ nᵢ / n`. -/
def minimumCoop {g : ℕ} (x : Comp g) : ℝ := (⨅ i, (x (some i) : ℝ)) / (total x : ℝ)

/-- Effective fidelity `q̃ = max(q, qσ)`. -/
def qEff (q σ : ℝ) : ℝ := max q (q * σ)

/-- Exponent `β = ⌈2 / (1 - q̃)⌉` of the collapse bound. -/
def betaExp (q σ : ℝ) : ℕ := ⌈2 / (1 - qEff q σ)⌉₊

/-! ### Fluid limit -/

/-- Mean copying cost `h(f) = f + (1 - f)/σ` of a cell with gene fraction `f`. -/
def fluidH (σ f : ℝ) : ℝ := f + (1 - f) / σ

/-- Fluid vector field `df/d ln n = f (q / h(f) - 1)` of the gene fraction. -/
def fluidField (q σ f : ℝ) : ℝ := f * (q / fluidH σ f - 1)

/-- Eigen plateau `f* = (qσ - 1)/(σ - 1)`. -/
def fluidPlateau (q σ : ℝ) : ℝ := (q * σ - 1) / (σ - 1)

/-- Slow-parasite threshold `σ*(g, q) = (1 - q^{g-1}) / (q (1 - q^{g-2}))`, for `g ≥ 3` and `0 < q < 1`.
At `g = 2` the denominator vanishes and Lean's division returns `0`; the paper's threshold is then
infinite, and that case is `slow_parasites_g2`. -/
def sigmaStar (g : ℕ) (q : ℝ) : ℝ := (1 - q ^ (g - 1)) / (q * (1 - q ^ (g - 2)))

/-! ### Hypercycles -/

/-- Predecessor of member `i` on a ring of `g` members: `i - 1`, and `g - 1` for `i = 0`. -/
def hcPred {g : ℕ} (i : Fin g) : Fin g :=
  ⟨if (i : ℕ) = 0 then g - 1 else (i : ℕ) - 1,
    iteInduction (motive := fun n : ℕ => n < g)
      (fun _ => Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos)
      (fun _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)⟩

/-- Cyclic catalytic flux `φ(x) = ∑ᵢ xᵢ x_{i-1}`. -/
def hcPhi {g : ℕ} (x : Fin g → ℝ) : ℝ := ∑ i, x i * x (hcPred i)

/-- Elementary hypercycle vector field `ẋᵢ = xᵢ (x_{i-1} - φ(x))`. -/
def hcField {g : ℕ} (x : Fin g → ℝ) (i : Fin g) : ℝ := x i * (x (hcPred i) - hcPhi x)

/-- Jacobian of the elementary hypercycle at the centre `xᵢ = 1/g`:
`Jᵢⱼ = [j = i - 1]/g - 2/g²`. -/
def hcJac (g : ℕ) (i j : Fin g) : ℝ :=
  (if j = hcPred i then 1 / (g : ℝ) else 0) - 2 / (g : ℝ) ^ 2

/-- The root of unity `ζ = e^{2πi/g}`. -/
def hcRoot (g : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / g)

/-! ## Universal assortment floor -/

/-- A daughter of a mother holding `mᵢ` copies of gene `i` receives every gene with probability
`∏ᵢ (1 - 2^{-mᵢ})`. If the mother holds at most `2gM` genes, this is at most its value
`(1 - 2^{-2M})^g` at equal shares `mᵢ = 2M`. -/
theorem viable_prob_le {g M : ℕ} (hg : 0 < g) (m : Fin g → ℕ) (hm : ∑ i, m i ≤ 2 * g * M) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ m i) ≤ (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  exact StochasticCorrectorProofs.viable_prob_le (g := g) (M := M) (hg := hg) (m := m) (hm := hm)

/-- **Universal floor, row form.** For every nonnegative chemistry and every `r ≥ 0`, each row sum
of the renewal operator for division at `N = 2gM` is at most `2 (1 - 2^{-2M})^g`. -/
theorem renewal_rowsum_le {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (x : State g (2 * g * M)) :
    ∑ x', renewal rate (2 * g * M) r x x' ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  have hK : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (k : ℕ) (x y : Comp g),
      stepKernel rate r k x y = StochasticCorrectorProofs.stepKernel rate r k x y := by
    intro g rate r k
    induction k with
    | zero => intro x y; simp [stepKernel, StochasticCorrectorProofs.stepKernel]
    | succ k ih =>
      intro x y
      simp only [stepKernel, StochasticCorrectorProofs.stepKernel, ih]
      rfl
  have hR : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ),
      renewal rate N r = StochasticCorrectorProofs.renewal rate N r := by
    intro g rate N r
    unfold renewal StochasticCorrectorProofs.renewal cycleKernel
      StochasticCorrectorProofs.cycleKernel
    simp only [hK]
    rfl
  simp only [hR]
  exact StochasticCorrectorProofs.renewal_rowsum_le (g := g) (M := M) (hg := hg) (rate := rate) (hrate := hrate) (r := r) (hr := hr) (x := x)

/-- **Theorem 1 (universal assortment floor).** For every nonnegative chemistry and every `r ≥ 0`,
including `r = 0`, `specRad T(r) < 1` when `4^M ≤ g`, since then
`2 (1 - 4^{-M})^g ≤ 2 (1 - 1/g)^g < 1`. -/
theorem floor_specRad_lt_one {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (h4 : 4 ^ M ≤ g) :
    specRad (renewal rate (2 * g * M) r) < 1 := by
  have hK : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (k : ℕ) (x y : Comp g),
      stepKernel rate r k x y = StochasticCorrectorProofs.stepKernel rate r k x y := by
    intro g rate r k
    induction k with
    | zero => intro x y; simp [stepKernel, StochasticCorrectorProofs.stepKernel]
    | succ k ih =>
      intro x y
      simp only [stepKernel, StochasticCorrectorProofs.stepKernel, ih]
      rfl
  have hR : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ),
      renewal rate N r = StochasticCorrectorProofs.renewal rate N r := by
    intro g rate N r
    unfold renewal StochasticCorrectorProofs.renewal cycleKernel
      StochasticCorrectorProofs.cycleKernel
    simp only [hK]
    rfl
  simp only [hR]
  exact StochasticCorrectorProofs.floor_specRad_lt_one (g := g) (M := M) (hg := hg) (rate := rate) (hrate := hrate) (r := r) (hr := hr) (h4 := h4)

/-- For a finite nonnegative real square matrix `A`, a strictly positive vector `v` and
`c ≥ 0`, the componentwise inequality `Av ≤ cv` implies `ρ(A) ≤ c` (Collatz–Wielandt bound). -/
theorem specRad_le_of_test {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ} (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 ≤ c)
    (hAv : ∀ i, ∑ j, A i j * v j ≤ c * v i) : specRad A ≤ c := by
  exact StochasticCorrectorProofs.specRad_le_of_test (n := n) (A := A) (hA := hA) (v := v) (hv := hv) (c := c) (hc := hc) (hAv := hAv)

/-! ## Matched kinetics and cooperation laws -/

/-- Normalised sublinear kinetics never copy genes faster in total than linear kinetics:
`W = ∑ᵢ nᵢ^{1-θ} n̄^θ ≤ G` for `θ ∈ [0,1]`. -/
theorem sum_geneWeight_le {g : ℕ} (hg : 0 < g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Comp g) :
    ∑ i, geneWeight θ x i ≤ geneTotal x := by
  exact StochasticCorrectorProofs.sum_geneWeight_le (g := g) (hg := hg) (θ := θ) (h0 := h0) (h1 := h1) (x := x)

/-- The geometric-mean cooperation law is admissible. -/
theorem geometricCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (geometricCoop (g := g)) := by
  exact StochasticCorrectorProofs.geometricCoop_admissible (g := g) (hg := hg)

/-- The harmonic-mean cooperation law is admissible. -/
theorem harmonicCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (harmonicCoop (g := g)) := by
  exact StochasticCorrectorProofs.harmonicCoop_admissible (g := g) (hg := hg)

/-- The minimum cooperation law is admissible. -/
theorem minimumCoop_admissible {g : ℕ} (hg : 0 < g) : CoopAdmissible (minimumCoop (g := g)) := by
  exact StochasticCorrectorProofs.minimumCoop_admissible (g := g) (hg := hg)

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
  have hK : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (k : ℕ) (x y : Comp g),
      stepKernel rate r k x y = StochasticCorrectorProofs.stepKernel rate r k x y := by
    intro g rate r k
    induction k with
    | zero => intro x y; simp [stepKernel, StochasticCorrectorProofs.stepKernel]
    | succ k ih =>
      intro x y
      simp only [stepKernel, StochasticCorrectorProofs.stepKernel, ih]
      rfl
  have hR : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ),
      renewal rate N r = StochasticCorrectorProofs.renewal rate N r := by
    intro g rate N r
    unfold renewal StochasticCorrectorProofs.renewal cycleKernel
      StochasticCorrectorProofs.cycleKernel
    simp only [hK]
    rfl
  simp only [hR]
  exact StochasticCorrectorProofs.collapse_specRad_lt_one (g := g) (hg := hg) (θ := θ) (q := q) (σ := σ) (hθ0 := hθ0) (hθ1 := hθ1) (hq0 := hq0) (hq1 := hq1) (hσ := hσ) (hqσ := hqσ) (coop := coop) (hcoop := hcoop) (M := M) (hM := hM) (r := r) (hr := hr)

/-- For `0 < q < 1`, `σ > 0` and `qσ < 1`, the numerical coefficient bound in Theorem 3 is
`324 β³ ln(2gM)/(σ₋ 2gM) ≤ 4400 ln(2gM)/(σ₋ (1 - q̃)³ g M)`. Interpret the ratios for `gM > 0`. -/
theorem collapse_rate_le {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    (g M : ℕ) :
    324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) / (min σ 1 * (2 * g * M)) ≤
      4400 * Real.log (2 * g * M) / (min σ 1 * (1 - qEff q σ) ^ 3 * (g * M)) := by
  exact StochasticCorrectorProofs.collapse_rate_le (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hσ := hσ) (hqσ := hqσ) (g := g) (M := M)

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
  have hK : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (k : ℕ) (x y : Comp g),
      stepKernel rate r k x y = StochasticCorrectorProofs.stepKernel rate r k x y := by
    intro g rate r k
    induction k with
    | zero => intro x y; simp [stepKernel, StochasticCorrectorProofs.stepKernel]
    | succ k ih =>
      intro x y
      simp only [stepKernel, StochasticCorrectorProofs.stepKernel, ih]
      rfl
  have hR : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ),
      renewal rate N r = StochasticCorrectorProofs.renewal rate N r := by
    intro g rate N r
    unfold renewal StochasticCorrectorProofs.renewal cycleKernel
      StochasticCorrectorProofs.cycleKernel
    simp only [hK]
    rfl
  simp only [hR]
  exact StochasticCorrectorProofs.collapse_uniform (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hσ := hσ) (hqσ := hqσ) (ε := ε) (hε := hε)

/-! ## The Eigen plateau: fluid dynamics -/

/-- For `σ > 1` the algebraic identity `h((qσ - 1)/(σ - 1)) = q` holds. The plateau
lies in `(0,1]` in the physical regime `0 < q ≤ 1` and `qσ > 1`. -/
theorem fluidH_plateau {q σ : ℝ} (hσ1 : 1 < σ) : fluidH σ (fluidPlateau q σ) = q := by
  exact StochasticCorrectorProofs.fluidH_plateau (q := q) (σ := σ) (hσ1 := hσ1)

/-- **Proposition 5, above threshold.** For `0 < q ≤ 1` and `qσ > 1`, every solution of the
fluid ODE on `s ≥ 0` with `0 < f(0) ≤ 1` tends to `(qσ - 1)/(σ - 1)` as `s → ∞`. -/
theorem fluid_tendsto_plateau {q σ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hqσ : 1 < q * σ)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 < f 0)
    (hf1 : f 0 ≤ 1) : Tendsto f atTop (𝓝 (fluidPlateau q σ)) := by
  exact StochasticCorrectorProofs.fluid_tendsto_plateau (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hqσ := hqσ) (f := f) (hf := hf) (hf0 := hf0) (hf1 := hf1)

/-- **Proposition 5, below threshold.** For `0 ≤ q < 1`, `σ > 0` and `qσ < 1`, every
solution of the fluid ODE on `s ≥ 0` with `0 ≤ f(0) ≤ 1` tends to zero as `s → ∞`. -/
theorem fluid_tendsto_zero {q σ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 ≤ f 0)
    (hf1 : f 0 ≤ 1) : Tendsto f atTop (𝓝 0) := by
  exact StochasticCorrectorProofs.fluid_tendsto_zero (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hσ := hσ) (hqσ := hqσ) (f := f) (hf := hf) (hf0 := hf0) (hf1 := hf1)

/-! ## The linked chromosome and slow parasites -/

/-- **Proposition 8.** For `R > 0` and `r ≥ 0` the supplied checkpointed chromosome equation
`(1 + q^g) R/(R + r) = 1` is equivalent to `r = q^g R`. The model takes `q^g` as the probability
of faithful copying at all `g` independent sites of common fidelity `q ∈ [0,1]`. The equation
is an input and the algebraic equivalence holds for arbitrary real `q`. -/
theorem linkage_root {q R r : ℝ} (g : ℕ) (hR : 0 < R) (hr : 0 ≤ r) :
    (1 + q ^ g) * R / (R + r) = 1 ↔ r = q ^ g * R := by
  exact StochasticCorrectorProofs.linkage_root (q := q) (R := R) (r := r) (g := g) (hR := hR) (hr := hr)

/-- For rate `R > 0` and discount `r ≥ 0` the Laplace transform of an exponential holding
time is `R/(R+r)`. -/
theorem laplace_exp_holding {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ t in Set.Ioi (0 : ℝ), R * Real.exp (-R * t) * Real.exp (-r * t) = R / (R + r) := by
  exact StochasticCorrectorProofs.laplace_exp_holding (R := R) (r := r) (hR := hR) (hr := hr)

/-- **Corollary 10.** For `g ≥ 3`, `0 < q < 1` and `qσ > 1`, comparing the two formulas
gives `q f* > q^g` exactly when `σ > σ*(g,q)`. Identifying `q f*` with a limiting renewal
rate is outside this result. -/
theorem slow_parasites_iff {g : ℕ} (hg : 3 ≤ g) {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqσ : 1 < q * σ) : q ^ g < q * fluidPlateau q σ ↔ sigmaStar g q < σ := by
  exact StochasticCorrectorProofs.slow_parasites_iff (g := g) (hg := hg) (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hqσ := hqσ)

/-- For `g = 2`, `0 < q < 1` and `qσ > 1` the plateau formula satisfies `q f* < q²`. -/
theorem slow_parasites_g2 {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqσ : 1 < q * σ) :
    q * fluidPlateau q σ < q ^ 2 := by
  exact StochasticCorrectorProofs.slow_parasites_g2 (q := q) (σ := σ) (hq0 := hq0) (hq1 := hq1) (hqσ := hqσ)

/-- For each fixed `0 < q < 1` the slow-parasite threshold `σ*(g,q)` tends to `1/q` as
the gene count `g` tends to infinity. -/
theorem sigmaStar_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun g : ℕ => sigmaStar g q) atTop (𝓝 (1 / q)) := by
  exact StochasticCorrectorProofs.sigmaStar_tendsto (q := q) (hq0 := hq0) (hq1 := hq1)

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
  exact StochasticCorrectorProofs.bulk_log_ratio_deriv_ge (c := c) (q := q) (σ := σ) (x := x) (y := y) (u := u) (Ψ := Ψ) (t := t) (hc := hc) (hq1 := hq1) (hσ0 := hσ0) (hσ1 := hσ1) (hx := hx) (hy := hy) (hu := hu) (hx' := hx') (hu' := hu')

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
  exact StochasticCorrectorProofs.bulk_not_permanent (g := g) (c := c) (q := q) (σ := σ) (δ := δ) (hc := hc) (hq1 := hq1) (hσ0 := hσ0) (hσ1 := hσ1) (hδ := hδ) (x := x) (u := u) (Ψ := Ψ) (hx := hx) (hu := hu) (hu1 := hu1) (hx' := hx') (hu' := hu')

/-- **Theorem 12 (dimension threshold), `g ≤ 4`.** On the simplex the drift `1 - g φ` of
`V = ∑ ln xᵢ` is nonnegative. -/
theorem hc_drift_nonneg {g : ℕ} (hg : g ≤ 4) {x : Fin g → ℝ} (hsum : ∑ i, x i = 1) :
    0 ≤ 1 - g * hcPhi x := by
  exact StochasticCorrectorProofs.hc_drift_nonneg (g := g) (hg := hg) (x := x) (hsum := hsum)

/-- For `g ≤ 4`, along every elementary hypercycle solution with positive coordinates
summing to one at every real time, `V = ∑ᵢ ln xᵢ` is nondecreasing. -/
theorem hc_logprod_mono {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) :
    Monotone (fun t => ∑ i, Real.log (x t i)) := by
  exact StochasticCorrectorProofs.hc_logprod_mono (g := g) (hg := hg) (x := x) (hx := hx) (hsum := hsum) (hode := hode)

/-- For `g ≤ 4`, on a positive elementary hypercycle solution in the simplex defined for
all real times, `xᵢ(t) ≥ ∏ⱼ xⱼ(0)` for every `t ≥ 0` and member `i`. The bound depends on
the initial condition. -/
theorem hc_persistent {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin g) : ∏ j, x 0 j ≤ x t i := by
  exact StochasticCorrectorProofs.hc_persistent (g := g) (hg := hg) (x := x) (hx := hx) (hsum := hsum) (hode := hode) (t := t) (ht := ht) (i := i)

/-- **Theorem 12, `g ≥ 5`.** The drift `1 - g φ` of `V = ∑ ln xᵢ` is negative at an interior point of
the simplex. -/
theorem hc_drift_neg_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    ∃ x : Fin g → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧ 1 - g * hcPhi x < 0 := by
  exact StochasticCorrectorProofs.hc_drift_neg_ge5 (g := g) (hg5 := hg5)

/-- For `g ≥ 2`, the derivative of component `i` of the elementary field at the centre
along coordinate `j` of the ambient space is `hcJac g i j`. -/
theorem hc_jacobian_hasDeriv {g : ℕ} (hg : 2 ≤ g) (i j : Fin g) :
    HasDerivAt (fun s : ℝ => hcField (fun k => 1 / (g : ℝ) + s * (if k = j then 1 else 0)) i)
      (hcJac g i j) 0 := by
  exact StochasticCorrectorProofs.hc_jacobian_hasDeriv (g := g) (hg := hg) (i := i) (j := j)

/-- **Theorem 12, `g ≥ 5`: linear instability.** `(ζʲ)ⱼ`, `ζ = e^{2πi/g}`, is an eigenvector of the
Jacobian at the centre with eigenvalue `ζ⁻¹/g = e^{-2πi/g}/g`; its entries sum to `0`, so it is
tangent to the simplex; and the eigenvalue has positive real part `cos(2π/g)/g`. This is linear
instability only: the eigenvalues `ζ^{-k}/g` with `k` near `g/2` have negative real part (not
stated here), so the centre is not a repeller. -/
theorem hc_unstable_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    (∀ i, ∑ j, (hcJac g i j : ℂ) * hcRoot g ^ (j : ℕ) =
      ((hcRoot g)⁻¹ / g) * hcRoot g ^ (i : ℕ)) ∧ ∑ j : Fin g, hcRoot g ^ (j : ℕ) = 0 ∧
      0 < ((hcRoot g)⁻¹ / g).re := by
  exact StochasticCorrectorProofs.hc_unstable_ge5 (g := g) (hg5 := hg5)

end OriginOfLife.StochasticCorrector
