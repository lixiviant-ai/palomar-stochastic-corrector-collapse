module

public import StochasticCorrector.Fluid

/-!
# Stochastic corrector versus hypercycle

**Bulk hypercycle.** In a well-mixed hypercycle with any dilution flux `Ψ`, member `i` grows at
`c q x_{i-1} xᵢ - Ψ xᵢ` and its parasite at `(c/σ) x_{i-1} uᵢ + c (1-q) x_{i-1} xᵢ - Ψ uᵢ`. The dilution
cancels in `ln(uᵢ/xᵢ)`, whose derivative is at least `c (1-q) x_{i-1}` for positive shares,
`c > 0`, `q < 1` and `0 < σ ≤ 1`. An eventual common lower bound `δ > 0` on members would make
this log-ratio unbounded, contradicting `uᵢ ≤ 1` and `xᵢ ≥ δ`.

**Dimension threshold.** For the elementary hypercycle `ẋᵢ = xᵢ (x_{i-1} - φ)` the log-product
`V = ∑ ln xᵢ` has drift `1 - g φ`, a sum of squares on the simplex for `g ≤ 4`; for `g ≥ 5` it is
negative at some interior point, and the Jacobian at the centre has the eigenvalue `ζ⁻¹/g`,
`ζ = e^{2πi/g}`, whose real part `cos(2π/g)/g` is positive.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Filter Topology

set_option linter.unusedSimpArgs false

/-! ### The ring of members -/

theorem hcPred_injective {g : ℕ} : Function.Injective (hcPred (g := g)) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have h' := congrArg Fin.val h
  simp only [hcPred] at h'
  ext
  split_ifs at h' <;> omega

theorem hcPred_bijective {g : ℕ} : Function.Bijective (hcPred (g := g)) :=
  Finite.injective_iff_bijective.mp hcPred_injective

theorem sum_hcPred {g : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin g → M) :
    ∑ i, f (hcPred i) = ∑ i, f i :=
  Fintype.sum_bijective hcPred hcPred_bijective _ _ fun _ => rfl

/-! ### Bulk hypercycle -/

/-- **Bulk hypercycle, log-ratio.** With dilution flux `Ψ`, the log-ratio of a parasite `u` to its
member `x` (predecessor `y`) grows at least at rate `c (1-q) y` when `σ ≤ 1`. -/
theorem bulk_log_ratio_deriv_ge {c q σ : ℝ} {x y u Ψ : ℝ → ℝ} {t : ℝ}
    (hc : 0 ≤ c) (hq1 : q ≤ 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hx : 0 < x t) (hy : 0 ≤ y t) (hu : 0 < u t)
    (hx' : HasDerivAt x (c * q * y t * x t - Ψ t * x t) t)
    (hu' : HasDerivAt u (c / σ * y t * u t + c * (1 - q) * y t * x t - Ψ t * u t) t) :
    ∃ L', HasDerivAt (fun s => Real.log (u s / x s)) L' t ∧ c * (1 - q) * y t ≤ L' := by
  have hd := (hu'.div hx' hx.ne').log (div_pos hu hx).ne'
  refine ⟨_, hd, le_of_le_of_eq (b := c * y t * (1 / σ - q) + c * (1 - q) * y t * x t / u t) ?_ ?_⟩
  · have h1 : 1 - q ≤ 1 / σ - q := by
      have : (1 : ℝ) ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; linarith
      linarith
    have h2 : 0 ≤ c * (1 - q) * y t * x t / u t := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    have h3 : c * y t * (1 - q) ≤ c * y t * (1 / σ - q) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hy)
    nlinarith
  · rw [Pi.div_apply]
    field_simp
    ring

/-- With a parasite that is not slower than its member (`σ ≤ 1`) and any fidelity `q < 1`, no
positive solution keeps every member above a level `δ > 0` for all `t ≥ 0`. -/
theorem bulk_not_always_above {g : ℕ} [NeZero g] {c q σ δ : ℝ} (hc : 0 < c) (hq1 : q < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ) {x u : Fin g → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hx : ∀ i t, 0 ≤ t → 0 < x i t) (hu : ∀ i t, 0 ≤ t → 0 < u i t)
    (hu1 : ∀ i t, 0 ≤ t → u i t ≤ 1)
    (hx' : ∀ i t, 0 ≤ t → HasDerivAt (x i) (c * q * x (hcPred i) t * x i t - Ψ t * x i t) t)
    (hu' : ∀ i t, 0 ≤ t → HasDerivAt (u i)
      (c / σ * x (hcPred i) t * u i t + c * (1 - q) * x (hcPred i) t * x i t - Ψ t * u i t) t) :
    ¬ ∀ i t, 0 ≤ t → δ ≤ x i t := by
  intro H
  set i : Fin g := 0
  set κ := c * (1 - q) * δ with hκ
  have hκ0 : 0 < κ := by
    have : 0 < 1 - q := by linarith
    positivity
  set L : ℝ → ℝ := fun s => Real.log (u i s / x i s) with hL
  have hw : ∀ s, 0 ≤ s → HasDerivAt L (deriv L s) s ∧ κ ≤ deriv L s := fun s hs => by
    obtain ⟨L', hd, hle⟩ := bulk_log_ratio_deriv_ge hc.le hq1.le hσ0 hσ1 (hx i s hs)
      (hδ.le.trans (H _ s hs)) (hu i s hs) (hx' i s hs) (hu' i s hs)
    rw [hd.deriv]
    refine ⟨hd, le_trans ?_ hle⟩
    exact mul_le_mul_of_nonneg_left (H (hcPred i) s hs) (mul_nonneg hc.le (by linarith))
  have hanti := antitone_of_hasDerivAt (u := fun s => L 0 + κ * s - L s)
    (u' := fun s => κ * 1 - deriv L s)
    (fun s hs => (((hasDerivAt_id' s).const_mul κ).const_add (L 0)).sub (hw s hs).1)
    (fun s hs => by linarith [(hw s hs).2])
  have hlow : ∀ s, 0 ≤ s → L 0 + κ * s ≤ L s := fun s hs => by
    have := hanti s hs
    simp only [mul_zero, add_zero, sub_self] at this
    linarith
  have hbound : ∀ s, 0 ≤ s → x i s ≤ Real.exp (-(L 0 + κ * s)) := fun s hs => by
    have hxs := hx i s hs
    have h1 : Real.exp (L 0 + κ * s) ≤ u i s / x i s :=
      calc Real.exp (L 0 + κ * s) ≤ Real.exp (L s) := Real.exp_le_exp.mpr (hlow s hs)
        _ = u i s / x i s := Real.exp_log (div_pos (hu i s hs) hxs)
    rw [Real.exp_neg, le_inv_comm₀ hxs (Real.exp_pos _)]
    calc Real.exp (L 0 + κ * s) ≤ u i s / x i s := h1
      _ ≤ 1 / x i s := by gcongr; exact hu1 i s hs
      _ = (x i s)⁻¹ := one_div _
  have hlim : Tendsto (fun s => Real.exp (-(L 0 + κ * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hκ0)))
  have hx0 : Tendsto (x i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards [eventually_ge_atTop 0] with s hs using (hx i s hs).le)
      (by filter_upwards [eventually_ge_atTop 0] with s hs using hbound s hs)
  have := ge_of_tendsto hx0 (by filter_upwards [eventually_ge_atTop 0] with s hs using H i s hs)
  linarith

/-- **Bulk hypercycle is never permanent.** With a parasite that is not slower than its member
(`σ ≤ 1`) and any fidelity `q < 1`, no positive solution keeps every member above a level `δ > 0`
from some time `T` on: the dilution flux is arbitrary, so a solution that did could be restarted
at `T`. -/
theorem bulk_not_permanent {g : ℕ} [NeZero g] {c q σ δ : ℝ} (hc : 0 < c) (hq1 : q < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ) {x u : Fin g → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hx : ∀ i t, 0 ≤ t → 0 < x i t) (hu : ∀ i t, 0 ≤ t → 0 < u i t)
    (hu1 : ∀ i t, 0 ≤ t → u i t ≤ 1)
    (hx' : ∀ i t, 0 ≤ t → HasDerivAt (x i) (c * q * x (hcPred i) t * x i t - Ψ t * x i t) t)
    (hu' : ∀ i t, 0 ≤ t → HasDerivAt (u i)
      (c / σ * x (hcPred i) t * u i t + c * (1 - q) * x (hcPred i) t * x i t - Ψ t * u i t) t) :
    ¬ ∃ T, ∀ i t, T ≤ t → δ ≤ x i t := by
  rintro ⟨T, H⟩
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  have hTT : T ≤ max T 0 := le_max_left _ _
  exact bulk_not_always_above (x := fun i s => x i (s + max T 0))
    (u := fun i s => u i (s + max T 0)) (Ψ := fun s => Ψ (s + max T 0)) hc hq1 hσ0 hσ1 hδ
    (fun i t ht => hx i _ (by linarith)) (fun i t ht => hu i _ (by linarith))
    (fun i t ht => hu1 i _ (by linarith))
    (fun i t ht => HasDerivAt.comp_add_const t (max T 0) (hx' i (t + max T 0) (by linarith)))
    (fun i t ht => HasDerivAt.comp_add_const t (max T 0) (hu' i (t + max T 0) (by linarith)))
    (fun i t ht => H i _ (by linarith))

/-! ### Dimension threshold, `g ≤ 4` -/

/-- **Dimension threshold, `g ≤ 4`.** On the simplex the drift `1 - g φ` of `V = ∑ ln xᵢ` is
nonnegative: it is a sum of squares. -/
theorem hc_drift_nonneg {g : ℕ} (hg : g ≤ 4) {x : Fin g → ℝ} (hsum : ∑ i, x i = 1) :
    0 ≤ 1 - g * hcPhi x := by
  interval_cases g
  · simp at hsum
  · have h0 : hcPred (0 : Fin 1) = 0 := by decide
    simp only [hcPhi, Fin.sum_univ_one, h0] at hsum ⊢
    rw [hsum]
    norm_num
  · have h0 : hcPred (0 : Fin 2) = 1 := by decide
    have h1 : hcPred (1 : Fin 2) = 0 := by decide
    simp only [hcPhi, Fin.sum_univ_two, h0, h1] at hsum ⊢
    have hs : (x 0 + x 1) ^ 2 = 1 := by rw [hsum]; norm_num
    push_cast
    nlinarith [sq_nonneg (x 0 - x 1)]
  · have h0 : hcPred (0 : Fin 3) = 2 := by decide
    have h1 : hcPred (1 : Fin 3) = 0 := by decide
    have h2 : hcPred (2 : Fin 3) = 1 := by decide
    simp only [hcPhi, Fin.sum_univ_three, h0, h1, h2] at hsum ⊢
    have hs : (x 0 + x 1 + x 2) ^ 2 = 1 := by rw [hsum]; norm_num
    push_cast
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]
  · have h0 : hcPred (0 : Fin 4) = 3 := by decide
    have h1 : hcPred (1 : Fin 4) = 0 := by decide
    have h2 : hcPred (2 : Fin 4) = 1 := by decide
    have h3 : hcPred (3 : Fin 4) = 2 := by decide
    simp only [hcPhi, Fin.sum_univ_four, h0, h1, h2, h3] at hsum ⊢
    have hs : (x 0 + x 1 + x 2 + x 3) ^ 2 = 1 := by rw [hsum]; norm_num
    push_cast
    nlinarith [sq_nonneg (x 0 - x 1 + x 2 - x 3)]

/-- **Dimension threshold, `g ≤ 4`: permanence.** Along every positive solution of the elementary
hypercycle on the simplex, `V = ∑ ln xᵢ` is nondecreasing, so no member share can tend to `0`. -/
theorem hc_logprod_mono {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) :
    Monotone (fun t => ∑ i, Real.log (x t i)) := by
  have hV : ∀ t, HasDerivAt (fun s => ∑ i, Real.log (x s i))
      (∑ i, hcField (x t) i / x t i) t :=
    fun t => HasDerivAt.fun_sum fun i _ => (hode t i).log (hx t i).ne'
  refine monotone_of_deriv_nonneg (fun t => (hV t).differentiableAt) fun t => ?_
  rw [(hV t).deriv]
  have e : ∀ i, hcField (x t) i / x t i = x t (hcPred i) - hcPhi (x t) := fun i => by
    rw [hcField, mul_div_cancel_left₀ _ (hx t i).ne']
  simp only [e, sum_sub_distrib, sum_hcPred, hsum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact hc_drift_nonneg hg (hsum t)

/-- **Dimension threshold, `g ≤ 4`: no member is lost.** Along every positive solution of the
elementary hypercycle on the simplex, every member share stays above `∏ⱼ xⱼ(0) > 0` for all
`t ≥ 0`: `ln xᵢ(t) ≥ V(t) ≥ V(0)`, because the other logarithms are nonpositive. -/
theorem hc_persistent {g : ℕ} (hg : g ≤ 4) {x : ℝ → Fin g → ℝ}
    (hx : ∀ t i, 0 < x t i) (hsum : ∀ t, ∑ i, x t i = 1)
    (hode : ∀ t i, HasDerivAt (fun s => x s i) (hcField (x t) i) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin g) : ∏ j, x 0 j ≤ x t i := by
  have hmono : ∑ j, Real.log (x 0 j) ≤ ∑ j, Real.log (x t j) :=
    hc_logprod_mono hg hx hsum hode ht
  have hle1 : ∀ j, x t j ≤ 1 := fun j => by
    rw [← hsum t]
    exact single_le_sum (fun k _ => (hx t k).le) (mem_univ j)
  have hrest : ∑ j, Real.log (x t j) ≤ Real.log (x t i) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have : ∑ j ∈ univ.erase i, Real.log (x t j) ≤ 0 :=
      sum_nonpos fun j _ => Real.log_nonpos (hx t j).le (hle1 j)
    linarith
  have hprod : ∏ j, x 0 j = Real.exp (∑ j, Real.log (x 0 j)) := by
    rw [Real.exp_sum]
    exact (prod_congr rfl fun j _ => Real.exp_log (hx 0 j)).symm
  rw [hprod, ← Real.exp_log (hx t i)]
  exact Real.exp_le_exp.mpr (hmono.trans hrest)

/-! ### Dimension threshold, `g ≥ 5` -/

/-- **Dimension threshold, `g ≥ 5`.** The drift `1 - g φ` of `V = ∑ ln xᵢ` is negative at an explicit
interior point of the simplex (two adjacent members near `1/2`, the others at `1/(20 g)`). -/
theorem hc_drift_neg_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    ∃ x : Fin g → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧ 1 - g * hcPhi x < 0 := by
  have hgR : (5 : ℝ) ≤ g := by exact_mod_cast hg5
  set ε : ℝ := 1 / (20 * g) with hε
  set a : ℝ := (1 - ((g : ℝ) - 2) * ε) / 2 with ha
  have hεpos : 0 < ε := by positivity
  have hεg : ((g : ℝ) - 2) * ε ≤ 1 / 20 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha_lo : 19 / 40 ≤ a := by rw [ha]; linarith
  let f : ℕ → ℝ := fun k => if k < 2 then a else ε
  refine ⟨fun i => f i.val, ?_, ?_, ?_⟩
  · intro i
    simp only [f]
    split_ifs <;> linarith
  · rw [Fin.sum_univ_eq_sum_range (fun k => f k) g]
    obtain ⟨m, rfl⟩ : ∃ m, g = 2 + m := ⟨g - 2, by omega⟩
    rw [sum_range_add]
    have h1 : ∑ k ∈ range 2, f k = 2 * a := by
      simp [f, sum_range_succ]
      ring
    have hf : ∀ k, f (2 + k) = ε := fun k => ite_eq_right (by omega)
    have h2 : ∑ k ∈ range m, f (2 + k) = m * ε := by
      rw [sum_congr rfl fun k _ => hf k]
      simp
    rw [h1, h2, ha]
    push_cast
    ring
  · have hterm : ∀ i ∈ (univ : Finset (Fin g)), 0 ≤ f i.val * f (hcPred i).val := by
      intro i _
      simp only [f]
      split_ifs <;> positivity
    have hsingle := single_le_sum hterm (mem_univ (⟨1, by omega⟩ : Fin g))
    have hidx : ((hcPred (⟨1, by omega⟩ : Fin g)) : ℕ) = 0 := by simp [hcPred]
    simp only [hidx] at hsingle
    have hval : f 1 * f 0 = a * a := by simp [f]
    rw [hval] at hsingle
    have hphi : a * a ≤ hcPhi (fun i : Fin g => f i.val) := hsingle
    have : (1 : ℝ) < (g : ℝ) * (a * a) := by nlinarith
    have : (g : ℝ) * (a * a) ≤ (g : ℝ) * hcPhi (fun i : Fin g => f i.val) :=
      mul_le_mul_of_nonneg_left hphi (by positivity)
    linarith

/-- **Jacobian at the centre.** The partial derivative `∂ẋᵢ/∂xⱼ` of the elementary hypercycle field
at the centre `xₖ = 1/g` is `hcJac g i j = [j = i - 1]/g - 2/g²`. -/
theorem hc_jacobian_hasDeriv {g : ℕ} (hg : 2 ≤ g) (i j : Fin g) :
    HasDerivAt (fun s : ℝ => hcField (fun k => 1 / (g : ℝ) + s * (if k = j then 1 else 0)) i)
      (hcJac g i j) 0 := by
  set e : Fin g → ℝ := fun k => if k = j then 1 else 0 with he
  have hg0 : (g : ℝ) ≠ 0 := by
    have : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    exact this.ne'
  have hy : ∀ k, HasDerivAt (fun s : ℝ => 1 / (g : ℝ) + s * e k) (e k) 0 := fun k => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (e k)).const_add (1 / (g : ℝ))
  have hφ : HasDerivAt (fun s : ℝ => hcPhi (fun k => 1 / (g : ℝ) + s * e k))
      (∑ k, (e k * (1 / g + 0 * e (hcPred k)) + (1 / g + 0 * e k) * e (hcPred k))) 0 :=
    HasDerivAt.fun_sum fun k _ => (hy k).mul (hy (hcPred k))
  refine ((hy i).mul ((hy (hcPred i)).sub hφ)).congr_deriv ?_
  have hse : ∑ k, e k = 1 := by simp [he]
  have hsep : ∑ k, e (hcPred k) = 1 := by rw [sum_hcPred]; exact hse
  have hphi0 : hcPhi (fun k => 1 / (g : ℝ) + 0 * e k) = 1 / g := by
    simp only [hcPhi, zero_mul, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hd : ∑ k, (e k * (1 / g + 0 * e (hcPred k)) + (1 / g + 0 * e k) * e (hcPred k)) =
      2 / g := by
    simp only [zero_mul, add_zero, sum_add_distrib, ← sum_mul, ← mul_sum, hse, hsep]
    ring
  simp only [Pi.sub_apply]
  rw [hphi0, hd]
  simp only [hcJac, he, zero_mul, add_zero]
  by_cases h : hcPred i = j
  · rw [ite_eq_left h.symm, ite_eq_left h]
    field_simp
    ring
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    field_simp
    ring

/-- `ζ = e^{2πi/g}` is a primitive `g`-th root of unity. -/
theorem hcRoot_isPrimitiveRoot {g : ℕ} (hg : 0 < g) : IsPrimitiveRoot (hcRoot g) g :=
  Complex.isPrimitiveRoot_exp g (by omega)

/-- **Dimension threshold, `g ≥ 5`: linear instability.** The vector `(ζʲ)ⱼ`, `ζ = e^{2πi/g}`, is an
eigenvector of the Jacobian at the centre with eigenvalue `ζ⁻¹/g = e^{-2πi/g}/g`; its entries sum to
`0`, so it is tangent to the simplex; and the eigenvalue has positive real part `cos(2π/g)/g`. -/
theorem hc_unstable_ge5 {g : ℕ} (hg5 : 5 ≤ g) :
    (∀ i, ∑ j, (hcJac g i j : ℂ) * hcRoot g ^ (j : ℕ) =
      ((hcRoot g)⁻¹ / g) * hcRoot g ^ (i : ℕ)) ∧ ∑ j : Fin g, hcRoot g ^ (j : ℕ) = 0 ∧
      0 < ((hcRoot g)⁻¹ / g).re := by
  have hg0 : 0 < g := by omega
  have hζ := hcRoot_isPrimitiveRoot hg0
  have hζ0 : hcRoot g ≠ 0 := hζ.ne_zero (by omega)
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hsum : ∑ j : Fin g, hcRoot g ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => hcRoot g ^ j) g]
    exact hζ.geom_sum_eq_zero (by omega)
  refine ⟨fun i => ?_, hsum, ?_⟩
  · have hJ : ∀ j, (hcJac g i j : ℂ) = (if j = hcPred i then 1 / (g : ℂ) else 0) - 2 / (g : ℂ) ^ 2 :=
      fun j => by
        unfold hcJac
        split_ifs <;> push_cast <;> ring
    simp only [hJ, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      ← mul_sum, hsum, mul_zero, sub_zero]
    have hpow : hcRoot g ^ ((hcPred i : Fin g) : ℕ) = (hcRoot g)⁻¹ * hcRoot g ^ (i : ℕ) := by
      have hi := i.isLt
      simp only [hcPred]
      split_ifs with h
      · rw [h, pow_zero, mul_one]
        exact eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul (by omega), hζ.pow_eq_one])
      · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ, mul_comm (hcRoot g ^ k), ← mul_assoc,
          inv_mul_cancel₀ hζ0, one_mul]
    rw [hpow]
    field_simp
  · have hre : ((hcRoot g)⁻¹).re = Real.cos (2 * Real.pi / g) := by
      have : (hcRoot g)⁻¹ = Complex.exp (((-(2 * Real.pi / g) : ℝ) : ℂ) * Complex.I) := by
        rw [hcRoot, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Complex.div_natCast_re, hre]
    apply div_pos _ (by exact_mod_cast hg0)
    have hgR : (5 : ℝ) ≤ g := by exact_mod_cast hg5
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < 2 * Real.pi / g := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]

end StochasticCorrectorProofs
