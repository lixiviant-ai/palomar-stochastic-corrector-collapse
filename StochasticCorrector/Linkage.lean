module

public import StochasticCorrector.Fluid

/-!
# The linked chromosome and slow parasites

* `linkage_root`: the renewal equation `(1 + q^g) R/(R + r) = 1` of a checkpointed chromosome has the
  root `r = q^g R`.
* `laplace_exp_holding`: the Laplace transform of an exponential holding time of rate `R` is
  `R/(R + r)`.
* `slow_parasites_iff`, `slow_parasites_g2`, `sigmaStar_tendsto`: comparison of the Eigen plateau
  `q f*` with the chromosome's `q^g`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Set Filter Topology MeasureTheory

set_option linter.unusedSimpArgs false

/-- **Linkage identity.** The renewal equation of a checkpointed chromosome cell has the root
`r = q^g R`. -/
theorem linkage_root {q R r : ℝ} (g : ℕ) (hR : 0 < R) (hr : 0 ≤ r) :
    (1 + q ^ g) * R / (R + r) = 1 ↔ r = q ^ g * R := by
  rw [div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

/-- Laplace transform of an exponential holding time: `∫₀^∞ R e^{-R t} e^{-r t} dt = R/(R + r)`. -/
theorem laplace_exp_holding {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), R * Real.exp (-R * t) * Real.exp (-r * t) = R / (R + r) := by
  have e : (fun t : ℝ => R * Real.exp (-R * t) * Real.exp (-r * t)) =
      fun t => R * Real.exp (-(R + r) * t) := by
    funext t
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, mul_one_div]

/-- **Slow parasites.** For `g ≥ 3` and `qσ > 1` the Eigen plateau `q f*` beats the chromosome's
`q^g` if and only if `σ > σ*(g, q)`. -/
theorem slow_parasites_iff {g : ℕ} (hg : 3 ≤ g) {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqσ : 1 < q * σ) : q ^ g < q * fluidPlateau q σ ↔ sigmaStar g q < σ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  have hσ1 : 1 < σ := one_lt_sigma_of hq0 hq1.le hqσ
  set p := q ^ (m + 1) with hp
  have hp1 : p < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have e1 : q ^ (m + 3) = q * q * p := by rw [hp]; ring
  have e2 : sigmaStar (m + 3) q = (1 - q * p) / (q * (1 - p)) := by
    unfold sigmaStar
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, hp]
    ring
  rw [e1, e2]
  unfold fluidPlateau
  have hs : 0 < σ - 1 := by linarith
  have hd : 0 < q * (1 - p) := mul_pos hq0 (by linarith)
  rw [div_lt_iff₀ hd, mul_div_assoc', lt_div_iff₀ hs]
  constructor <;> intro h <;> nlinarith

/-- **Slow parasites, `g = 2`.** The plateau never beats the chromosome: `q f* < q²`. -/
theorem slow_parasites_g2 {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqσ : 1 < q * σ) :
    q * fluidPlateau q σ < q ^ 2 := by
  have hσ1 : 1 < σ := one_lt_sigma_of hq0 hq1.le hqσ
  unfold fluidPlateau
  have hs : 0 < σ - 1 := by linarith
  have h : (q * σ - 1) / (σ - 1) < q := by rw [div_lt_iff₀ hs]; linarith
  calc q * ((q * σ - 1) / (σ - 1)) < q * q := mul_lt_mul_of_pos_left h hq0
    _ = q ^ 2 := by ring

/-- `σ*(g, q) → 1/q` as `g → ∞`. -/
theorem sigmaStar_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun g : ℕ => sigmaStar g q) atTop (𝓝 (1 / q)) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have h1 : Tendsto (fun g : ℕ => q ^ (g - 1)) atTop (𝓝 0) := h0.comp (tendsto_sub_atTop_nat 1)
  have h2 : Tendsto (fun g : ℕ => q ^ (g - 2)) atTop (𝓝 0) := h0.comp (tendsto_sub_atTop_nat 2)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have h4 := (tendsto_const_nhds (x := q)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
  have h5 := h3.div h4 (by simp [hq0.ne'])
  have e : (1 - 0) / (q * (1 - 0)) = 1 / q := by ring
  rw [e] at h5
  exact h5

end StochasticCorrectorProofs
