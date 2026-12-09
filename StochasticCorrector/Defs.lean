module

public import Mathlib

/-!
# Definitions: the protocell renewal model

These definitions are those of `Challenge.lean`, character for character.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset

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

end StochasticCorrectorProofs
