module

public import StochasticCorrector.CollapseBounds
public import StochasticCorrector.Kinetics

/-!
# Collapse: one division and one cycle

The test vector is `w(x) = R_β(G)/Q_α(n)` on newborns holding at most `3N/4` molecules and
`L w(x)` on larger newborns. This file bounds the expected weight of one daughter of a mother,
the supermartingale over a cycle, and the discount of gene-poor cycles.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

variable {g : ℕ}

/-- The test weight `w(z) = R_β(G_z) / Q_α(n_z)`. -/
def wfun (α : ℝ) (β : ℕ) (z : Comp g) : ℝ := rising (geneTotal z) β / qprod α (total z)

/-- The test vector as a function of compositions: `w` on normal viable newborns, `L w` on
oversized viable newborns, and `1` elsewhere. -/
def vfun (α : ℝ) (β N : ℕ) (L : ℝ) (z : Comp g) : ℝ :=
  if Viable z ∧ total z ≤ N then
    (if (total z : ℝ) ≤ 3 * N / 4 then wfun α β z else L * wfun α β z)
  else 1

theorem wfun_nonneg {α : ℝ} (hα : 0 ≤ α) (β : ℕ) (z : Comp g) : 0 ≤ wfun α β z :=
  div_nonneg (rising_nonneg (by positivity) β) (qprod_pos hα _).le

theorem geneTotal_le_total (z : Comp g) : geneTotal z ≤ total z := by
  unfold total geneTotal; rw [Fintype.sum_option]; omega

/-- `w(z) ≤ R_β(N)/Q_α(N)` whenever `z` holds at most `N` molecules. -/
theorem wfun_le_max {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {z : Comp g}
    (hz : total z ≤ N) : wfun α β z ≤ rising N β / qprod α N := by
  unfold wfun
  rcases Nat.eq_zero_or_pos (total z) with h0 | hpos
  · have hG : geneTotal z = 0 := by have := geneTotal_le_total z; omega
    rw [hG]
    rcases Nat.eq_zero_or_pos β with hβ | hβ
    · subst hβ
      simp only [rising, range_zero, prod_empty]
      rw [h0]
      have hα0 : α = 0 := le_antisymm (by simpa using hαβ) hα
      subst hα0
      simp [qprod]
    · have : rising ((0 : ℕ) : ℝ) β = 0 := by
        unfold rising
        exact prod_eq_zero (mem_range.mpr hβ) (by simp)
      rw [this, zero_div]
      exact div_nonneg (rising_nonneg (by positivity) β) (qprod_pos hα N).le
  · calc rising (geneTotal z : ℝ) β / qprod α (total z)
        ≤ rising (total z : ℝ) β / qprod α (total z) :=
          div_le_div_of_nonneg_right (rising_mono (by positivity)
            (by exact_mod_cast geneTotal_le_total z) β) (qprod_pos hα _).le
      _ ≤ rising N β / qprod α N := rising_div_qprod_mono hα hαβ hpos hz

/-- A viable composition with at most `N` molecules has `w(z) ≥ β!/Q_α(N)`. -/
theorem wfun_ge_min (hg : 0 < g) {α : ℝ} (hα : 0 ≤ α) {β N : ℕ} {z : Comp g} (hv : Viable z)
    (hz : total z ≤ N) : (β.factorial : ℝ) / qprod α N ≤ wfun α β z := by
  unfold wfun
  have hG : 1 ≤ geneTotal z := by
    have := hv ⟨0, hg⟩
    have : z (some ⟨0, hg⟩) ≤ geneTotal z := by
      unfold geneTotal
      exact single_le_sum (f := fun j => z (some j)) (fun j _ => Nat.zero_le _) (mem_univ _)
    omega
  rw [← rising_one]
  calc rising 1 β / qprod α N ≤ rising (geneTotal z : ℝ) β / qprod α N :=
        div_le_div_of_nonneg_right (rising_mono zero_le_one (by exact_mod_cast hG) β)
          (qprod_pos hα N).le
    _ ≤ rising (geneTotal z : ℝ) β / qprod α (total z) :=
        div_le_div_of_nonneg_left (rising_nonneg (by positivity) β) (qprod_pos hα _)
          (qprod_mono hα hz)

theorem total_le_of_mem_box {y z : Comp g} (hz : z ∈ box y) : total z ≤ total y := by
  simp only [box, Fintype.mem_piFinset, mem_range] at hz
  exact sum_le_sum fun s _ => Nat.lt_succ_iff.mp (hz s)

/-- Pointwise bound on the weight of one daughter, by size class. Here `wmax = R_β(N)/Q_α(N)`,
`a` is the small-daughter cut and `m₀ = ⌊a⌋ + 1`. -/
theorem daughter_weight_le {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {L a : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) {y z : Comp g} (hy : total y = N) (hz : z ∈ box y) :
    (if Viable z then vfun α β N L z else 0) ≤
      rising N β / qprod α N * (if (total z : ℝ) ≤ a then 1 else 0) +
      rising (geneTotal z) β / qprod α (⌊a⌋₊ + 1) +
      L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
  have hzN : total z ≤ N := hy ▸ total_le_of_mem_box hz
  have hw0 := wfun_nonneg hα β z
  have hwmax := wfun_le_max hα hαβ hzN
  have hmax0 : 0 ≤ rising N β / qprod α N := hw0.trans hwmax
  have hR0 : 0 ≤ rising (geneTotal z) β / qprod α (⌊a⌋₊ + 1) :=
    div_nonneg (rising_nonneg (by positivity) β) (qprod_pos hα _).le
  have hI1 : 0 ≤ rising N β / qprod α N * (if (total z : ℝ) ≤ a then 1 else 0) := by
    split_ifs <;> simp [hmax0]
  have hI3 : 0 ≤ L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
    split_ifs <;> simp [mul_nonneg hL hmax0]
  by_cases hv : Viable z
  · rw [ite_eq_left hv]
    unfold vfun
    rw [ite_eq_left ⟨hv, hzN⟩]
    by_cases hsize : (total z : ℝ) ≤ 3 * N / 4
    · rw [ite_eq_left hsize]
      by_cases hsmall : (total z : ℝ) ≤ a
      · rw [ite_eq_left hsmall]; linarith
      · rw [ite_eq_right hsmall]
        have hlt : (⌊a⌋₊ : ℝ) < total z := lt_of_le_of_lt (Nat.floor_le ha) (not_le.mp hsmall)
        have hlt' : ⌊a⌋₊ < total z := by exact_mod_cast hlt
        have hm : ⌊a⌋₊ + 1 ≤ total z := hlt'
        have : wfun α β z ≤ rising (geneTotal z) β / qprod α (⌊a⌋₊ + 1) :=
          div_le_div_of_nonneg_left (rising_nonneg (by positivity) β) (qprod_pos hα _)
            (qprod_mono hα hm)
        linarith
    · rw [ite_eq_right hsize]
      have hover : 3 * (N : ℝ) / 4 ≤ total z := (not_le.mp hsize).le
      rw [ite_eq_left hover]
      have : L * wfun α β z ≤ L * (rising N β / qprod α N) := mul_le_mul_of_nonneg_left hwmax hL
      linarith
  · rw [ite_eq_right hv]; linarith

/-- Crude pointwise bound: `w ≤ wmax` on normal daughters and `L w ≤ L wmax` on oversized ones. -/
theorem daughter_weight_le_crude {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {L : ℝ}
    (hL : 0 ≤ L) {y z : Comp g} (hy : total y = N) (hz : z ∈ box y) :
    (if Viable z then vfun α β N L z else 0) ≤
      rising N β / qprod α N +
      L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
  have hzN : total z ≤ N := hy ▸ total_le_of_mem_box hz
  have hw0 := wfun_nonneg hα β z
  have hwmax := wfun_le_max hα hαβ hzN
  have hmax0 : 0 ≤ rising N β / qprod α N := hw0.trans hwmax
  by_cases hv : Viable z
  · rw [ite_eq_left hv]
    unfold vfun
    rw [ite_eq_left ⟨hv, hzN⟩]
    by_cases hsize : (total z : ℝ) ≤ 3 * N / 4
    · rw [ite_eq_left hsize]
      have : 0 ≤ L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
        split_ifs <;> simp [mul_nonneg hL hmax0]
      linarith
    · rw [ite_eq_right hsize, ite_eq_left (not_le.mp hsize).le]
      have : L * wfun α β z ≤ L * (rising N β / qprod α N) := mul_le_mul_of_nonneg_left hwmax hL
      linarith
  · rw [ite_eq_right hv]
    have : 0 ≤ L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
      split_ifs <;> simp [mul_nonneg hL hmax0]
    linarith

/-- Expected weight of one daughter, by size class. -/
theorem mother_sum_le {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {L a : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) {y : Comp g} (hy : total y = N) :
    ∑ z ∈ box y, splitProb y z * (if Viable z then vfun α β N L z else 0) ≤
      rising N β / qprod α N * ∑ z ∈ box y, splitProb y z * (if (total z : ℝ) ≤ a then 1 else 0) +
      (∑ z ∈ box y, splitProb y z * rising (geneTotal z) β) / qprod α (⌊a⌋₊ + 1) +
      L * (rising N β / qprod α N) *
        ∑ z ∈ box y, splitProb y z * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
  calc ∑ z ∈ box y, splitProb y z * (if Viable z then vfun α β N L z else 0)
      ≤ ∑ z ∈ box y, splitProb y z * (rising N β / qprod α N * (if (total z : ℝ) ≤ a then 1 else 0) +
          rising (geneTotal z) β / qprod α (⌊a⌋₊ + 1) +
          L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0)) :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
          (daughter_weight_le hα hαβ hL ha hy hz) (splitProb_nonneg y z)
    _ = _ := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_div]
        congr 1; congr 1
        all_goals refine sum_congr rfl fun z _ => by ring

/-- Crude expected weight of one daughter. -/
theorem mother_sum_le_crude {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {L : ℝ}
    (hL : 0 ≤ L) {y : Comp g} (hy : total y = N) :
    ∑ z ∈ box y, splitProb y z * (if Viable z then vfun α β N L z else 0) ≤
      rising N β / qprod α N +
      L * (rising N β / qprod α N) *
        ∑ z ∈ box y, splitProb y z * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
  calc ∑ z ∈ box y, splitProb y z * (if Viable z then vfun α β N L z else 0)
      ≤ ∑ z ∈ box y, splitProb y z * (rising N β / qprod α N +
          L * (rising N β / qprod α N) * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0)) :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
          (daughter_weight_le_crude hα hαβ hL hy hz) (splitProb_nonneg y z)
    _ = (∑ z ∈ box y, splitProb y z) * (rising N β / qprod α N) +
          L * (rising N β / qprod α N) *
            ∑ z ∈ box y, splitProb y z * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) := by
        simp only [mul_add, sum_add_distrib, sum_mul, mul_sum]
        congr 1; refine sum_congr rfl fun z _ => by ring
    _ = _ := by rw [sum_splitProb, one_mul]

/-- The weight `w` is a supermartingale over the stochastic-corrector cycle:
`∑ₛ rate(x,s) w(x+s) ≤ Λ(x) w(x)` with `α = q̃ β`. -/
theorem scm_supermart_step (hg : 0 < g) {θ q σ : ℝ} {coop : Comp g → ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hq0 : 0 ≤ q) (hσ : 0 < σ) (hcoop : ∀ x, 0 ≤ coop x) {β : ℕ} (hβ : 1 ≤ β)
    (x : Comp g) :
    ∑ s, scmRate θ q σ coop x s * wfun (qEff q σ * β) β (addOne x s) ≤
      totalRate (scmRate θ q σ coop) x * wfun (qEff q σ * β) β x := by
  set α := qEff q σ * β with hαdef
  have hqe : 0 ≤ qEff q σ := le_trans hq0 (le_max_left _ _)
  have hα : 0 ≤ α := mul_nonneg hqe (by positivity)
  set G := geneTotal x with hGdef
  set n := total x with hndef
  set W := ∑ i, geneWeight θ x i with hWdef
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => geneWeight_nonneg θ x i
  have hWG : W ≤ G := sum_geneWeight_le hg hθ0 hθ1 x
  have hΦ := hcoop x
  -- rewrite the left side
  have hsplit : ∑ s, scmRate θ q σ coop x s * wfun α β (addOne x s) =
      (q * coop x * W * rising ((G + 1 : ℕ) : ℝ) β +
        coop x * ((1 - q) * W + (x none : ℝ) / σ) * rising (G : ℝ) β) / qprod α (n + 1) := by
    rw [Fintype.sum_option]
    simp only [wfun, total_addOne, geneTotal_addOne_none, geneTotal_addOne_some, scmRate]
    rw [add_div, add_comm]
    congr 1
    · rw [← sum_mul, ← mul_sum, mul_div_assoc]
    · ring
  rw [hsplit, totalRate_scm]
  have hQ := qprod_pos hα n
  have hQ1 := qprod_pos hα (n + 1)
  rcases Nat.eq_zero_or_pos G with hG0 | hGpos
  · -- no genes: no gene is ever added and `R_β(0) = 0`
    have hW : W = 0 := sum_geneWeight_eq_zero x hG0
    have hR0 : rising ((0 : ℕ) : ℝ) β = 0 := by
      unfold rising; exact prod_eq_zero (mem_range.mpr hβ) (by simp)
    rw [hW, hG0, hR0]
    simp only [mul_zero, zero_mul, zero_add, zero_div]
    unfold wfun
    rw [show geneTotal x = 0 from hG0, hR0, zero_div, mul_zero]
  · have hn : 1 ≤ n := le_trans hGpos (geneTotal_le_total x)
    rw [qprod_succ α hn]
    unfold wfun
    have hGr : (0 : ℝ) < G := by exact_mod_cast hGpos
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hR := rising_pos hGr β
    have hshift := rising_succ_shift (G : ℝ) β
    have hR1 : rising ((G + 1 : ℕ) : ℝ) β = rising (G : ℝ) β * ((G + β) / G) := by
      push_cast; field_simp; linarith [hshift]
    rw [hR1]
    have hu : (0 : ℝ) ≤ x none := by positivity
    have hn_eq : (n : ℝ) = G + x none := by
      have := total_eq x; simpa [G, n] using this
    have hcross := gene_add_cross hW0 hWG hu hq0 hσ
    -- goal: (qΦW R(G+β)/G + Φ((1-q)W+u/σ) R) / (Q(1+α/n)) ≤ Φ(W+u/σ) R / Q
    rw [div_le_iff₀ (by positivity)]
    have hQne := hQ.ne'
    have hkey : q * coop x * W * (rising (G : ℝ) β * ((G + β) / G)) +
        coop x * ((1 - q) * W + (x none : ℝ) / σ) * rising (G : ℝ) β ≤
        coop x * (W + (x none : ℝ) / σ) * rising (G : ℝ) β * (1 + α / n) := by
      have e1 : q * coop x * W * (rising (G : ℝ) β * ((G + β) / G)) +
          coop x * ((1 - q) * W + (x none : ℝ) / σ) * rising (G : ℝ) β =
          coop x * (W + (x none : ℝ) / σ) * rising (G : ℝ) β +
            coop x * rising (G : ℝ) β * (β * (q * W / G)) := by
        field_simp; ring
      have e2 : coop x * (W + (x none : ℝ) / σ) * rising (G : ℝ) β * (1 + α / n) =
          coop x * (W + (x none : ℝ) / σ) * rising (G : ℝ) β +
            coop x * rising (G : ℝ) β * (β * (qEff q σ * (W + (x none : ℝ) / σ) / n)) := by
        rw [hαdef]; field_simp
      rw [e1, e2]
      have : q * W / G ≤ qEff q σ * (W + (x none : ℝ) / σ) / n := by
        rw [div_le_div_iff₀ hGr hnr, hn_eq]
        nlinarith [hcross]
      have hc : 0 ≤ coop x * rising (G : ℝ) β := mul_nonneg hΦ hR.le
      nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ β by positivity)]
    calc _ = q * coop x * W * (rising (G : ℝ) β * ((G + β) / G)) +
          coop x * ((1 - q) * W + (x none : ℝ) / σ) * rising (G : ℝ) β := by ring
      _ ≤ coop x * (W + (x none : ℝ) / σ) * rising (G : ℝ) β * (1 + α / n) := hkey
      _ = _ := by
        try simp only [← hWdef, ← hGdef, ← hndef]
        field_simp

end StochasticCorrectorProofs
