module

public import StochasticCorrector.Kernel
public import StochasticCorrector.Split
public import StochasticCorrector.Floor

/-!
# Stochastic-corrector kinetics

The total gene weight never exceeds the gene count (`W ≤ G`), the probability that the next
molecule is a gene is at most `q̃ G / n`, and a cell with `G` genes reacts at total rate at most
`G / (g σ₋)`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

variable {g : ℕ}

theorem geneWeight_nonneg (θ : ℝ) (x : Comp g) (i : Fin g) : 0 ≤ geneWeight θ x i := by
  unfold geneWeight; positivity

/-- Normalised sublinear kinetics never copy genes faster in total than linear kinetics:
`W = ∑ᵢ nᵢ^{1-θ} n̄^θ ≤ G` for `θ ∈ [0,1]`. -/
theorem sum_geneWeight_le (hg : 0 < g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Comp g) :
    ∑ i, geneWeight θ x i ≤ geneTotal x := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hbar : 0 ≤ (geneTotal x : ℝ) / g := by positivity
  have hyoung : ∀ i, geneWeight θ x i ≤ (1 - θ) * x (some i) + θ * ((geneTotal x : ℝ) / g) :=
    fun i => Real.geom_mean_le_arith_mean2_weighted (by linarith) h0 (by positivity) hbar
      (by ring)
  calc ∑ i, geneWeight θ x i ≤ ∑ i, ((1 - θ) * x (some i) + θ * ((geneTotal x : ℝ) / g)) :=
        sum_le_sum fun i _ => hyoung i
    _ = (1 - θ) * geneTotal x + θ * (g * ((geneTotal x : ℝ) / g)) := by
        rw [sum_add_distrib, ← mul_sum]
        simp [geneTotal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = geneTotal x := by field_simp; ring

/-- With no genes the gene weight vanishes. -/
theorem sum_geneWeight_eq_zero {θ : ℝ} (x : Comp g) (hG : geneTotal x = 0) :
    ∑ i, geneWeight θ x i = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have hi : x (some i) = 0 := by
    have : x (some i) ≤ geneTotal x := by
      unfold geneTotal
      exact single_le_sum (f := fun j => x (some j)) (fun j _ => Nat.zero_le _) (mem_univ i)
    omega
  unfold geneWeight
  rw [hi, hG]
  simp only [Nat.cast_zero, zero_div]
  rcases eq_or_ne θ 0 with h | h
  · simp [h]
  · rw [Real.zero_rpow h, mul_zero]

theorem scmRate_nonneg {θ q σ : ℝ} {coop : Comp g → ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : 0 < σ) (hcoop : ∀ x, 0 ≤ coop x) (x : Comp g) (s : Species g) :
    0 ≤ scmRate θ q σ coop x s := by
  cases s with
  | some i => exact mul_nonneg (mul_nonneg hq0 (hcoop x)) (geneWeight_nonneg θ x i)
  | none =>
    exact mul_nonneg (hcoop x) (add_nonneg (mul_nonneg (by linarith)
      (sum_nonneg fun i _ => geneWeight_nonneg θ x i)) (by positivity))

theorem totalRate_scm (θ q σ : ℝ) (coop : Comp g → ℝ) (x : Comp g) :
    totalRate (scmRate θ q σ coop) x =
      coop x * (∑ i, geneWeight θ x i + (x none : ℝ) / σ) := by
  unfold totalRate
  rw [Fintype.sum_option]
  simp only [scmRate]
  rw [← mul_sum]
  ring

theorem geneRate_scm (θ q σ : ℝ) (coop : Comp g → ℝ) (x : Comp g) :
    ∑ i, scmRate θ q σ coop x (some i) = q * coop x * ∑ i, geneWeight θ x i := by
  simp only [scmRate]; rw [mul_sum]

theorem total_eq (x : Comp g) : (total x : ℝ) = geneTotal x + x none := by
  unfold total geneTotal; rw [Fintype.sum_option]; push_cast; ring

/-- Cross-multiplied gene-addition bound: `q W n ≤ q̃ G (W + u/σ)`, i.e. the next molecule is a gene
with probability at most `q̃ G / n`. -/
theorem gene_add_cross {W G u q σ : ℝ} (hW0 : 0 ≤ W) (hWG : W ≤ G) (hu : 0 ≤ u)
    (hq : 0 ≤ q) (hσ0 : 0 < σ) :
    q * W * (G + u) ≤ qEff q σ * G * (W + u / σ) := by
  unfold qEff
  set Q := max q (q * σ)
  have hQ1 : q ≤ Q := le_max_left _ _
  have hQ2 : q * σ ≤ Q := le_max_right _ _
  have hQu : q * u ≤ Q * (u / σ) := by
    have h1 : Q * (u / σ) = (Q / σ) * u := by ring
    have h2 : q ≤ Q / σ := by rw [le_div_iff₀ hσ0]; linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hu
  have hG0 : 0 ≤ G := le_trans hW0 hWG
  have t1 : q * W * G ≤ Q * G * W := by
    have := mul_le_mul_of_nonneg_right hQ1 (mul_nonneg hW0 hG0); nlinarith
  have t2 : W * (q * u) ≤ G * (Q * (u / σ)) := by
    have hqu0 : 0 ≤ q * u := mul_nonneg hq hu
    calc W * (q * u) ≤ G * (q * u) := mul_le_mul_of_nonneg_right hWG hqu0
      _ ≤ G * (Q * (u / σ)) := mul_le_mul_of_nonneg_left hQu hG0
  nlinarith

/-- Total reaction rate of a stochastic-corrector cell: `Λ(x) ≤ G / (g σ₋)`. -/
theorem totalRate_scm_le (hg : 0 < g) {θ q σ : ℝ} {coop : Comp g → ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hcoop : CoopAdmissible coop) (x : Comp g) :
    totalRate (scmRate θ q σ coop) x ≤ (geneTotal x : ℝ) / (g * min σ 1) := by
  rw [totalRate_scm]
  have hW := sum_geneWeight_le hg hθ0 hθ1 x
  have hW0 : 0 ≤ ∑ i, geneWeight θ x i := sum_nonneg fun i _ => geneWeight_nonneg θ x i
  obtain ⟨hc0, hc1⟩ := hcoop x
  have hm : 0 < min σ 1 := lt_min hσ one_pos
  have hm1 : min σ 1 ≤ 1 := min_le_right _ _
  have hu : (x none : ℝ) / σ ≤ (x none : ℝ) / min σ 1 :=
    div_le_div_of_nonneg_left (by positivity) hm (min_le_left _ _)
  have hG : (geneTotal x : ℝ) ≤ (geneTotal x : ℝ) / min σ 1 := by
    rw [le_div_iff₀ hm]; nlinarith [(geneTotal x).cast_nonneg (α := ℝ)]
  have hsum : ∑ i, geneWeight θ x i + (x none : ℝ) / σ ≤ (total x : ℝ) / min σ 1 := by
    rw [total_eq, add_div]; linarith
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  calc coop x * (∑ i, geneWeight θ x i + (x none : ℝ) / σ)
      ≤ coop x * ((total x : ℝ) / min σ 1) := mul_le_mul_of_nonneg_left hsum hc0
    _ = coop x * (total x : ℝ) / min σ 1 := by ring
    _ ≤ (geneTotal x : ℝ) / g / min σ 1 := div_le_div_of_nonneg_right hc1 hm.le
    _ = (geneTotal x : ℝ) / (g * min σ 1) := by rw [div_div]

end StochasticCorrectorProofs
