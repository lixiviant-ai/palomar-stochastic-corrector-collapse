module

public import StochasticCorrector.Split

/-!
# Analytic bounds for the collapse test vector

The test vector of the quantitative collapse theorem is `w(x) = R_β(G) / Q_α(n)` with the rising
factorial `R_β` and the normalising product `Q_α(n) = ∏_{1 ≤ m < n} (1 + α/m)`, which plays the role
of `Γ(n+α)/Γ(n)` (up to a constant factor) without Gamma functions.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

/-! ### The normalising product -/

/-- `Q_α(n) = ∏_{1 ≤ m < n} (1 + α/m)`. -/
def qprod (α : ℝ) (n : ℕ) : ℝ := ∏ m ∈ Ico 1 n, (1 + α / m)

theorem qprod_pos {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 < qprod α n :=
  prod_pos fun m _ => by positivity

theorem qprod_succ (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    qprod α (n + 1) = qprod α n * (1 + α / n) := by
  unfold qprod
  rw [prod_Ico_succ_top hn]

theorem qprod_le_succ {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : qprod α n ≤ qprod α (n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [qprod]
  · rw [qprod_succ α h]
    have : 1 ≤ 1 + α / n := by
      have : 0 ≤ α / n := by positivity
      linarith
    nlinarith [qprod_pos hα n]

theorem qprod_mono {α : ℝ} (hα : 0 ≤ α) {m n : ℕ} (h : m ≤ n) : qprod α m ≤ qprod α n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (qprod_le_succ hα _)

/-- One factor: `1 + α/n ≤ (n/(n-1))^α` for `n ≥ 2`. -/
theorem one_add_div_le_rpow {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    1 + α / n ≤ ((n : ℝ) / (n - 1)) ^ α := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) / (n - 1) := div_pos (by linarith) (by linarith)
  rw [Real.rpow_def_of_pos hpos]
  have hlog : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) / (n - 1)) := by
    have h1 : Real.log ((n - 1 : ℝ) / n) ≤ (n - 1 : ℝ) / n - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h2 : Real.log ((n : ℝ) / (n - 1)) = -Real.log ((n - 1 : ℝ) / n) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have : (n - 1 : ℝ) / n - 1 = -(1 / n) := by field_simp; ring
    linarith
  calc 1 + α / n ≤ Real.exp (α / n) := by linarith [Real.add_one_le_exp (α / n)]
    _ ≤ Real.exp (Real.log ((n : ℝ) / (n - 1)) * α) := by
        refine Real.exp_le_exp.mpr ?_
        calc α / n = α * (1 / n) := by ring
          _ ≤ α * Real.log ((n : ℝ) / (n - 1)) := mul_le_mul_of_nonneg_left hlog hα
          _ = Real.log ((n : ℝ) / (n - 1)) * α := by ring

/-- Ratio bound: `Q_α(N) / Q_α(m₀) ≤ ((N-1)/(m₀-1))^α` for `2 ≤ m₀ ≤ N`. -/
theorem qprod_ratio_le {α : ℝ} (hα : 0 ≤ α) {m₀ N : ℕ} (hm : 2 ≤ m₀) (hmN : m₀ ≤ N) :
    qprod α N / qprod α m₀ ≤ (((N : ℝ) - 1) / (m₀ - 1)) ^ α := by
  have hm' : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm
  induction hmN with
  | refl =>
    rw [div_self (qprod_pos hα _).ne', div_self (by linarith), Real.one_rpow]
  | @step N hN ih =>
    have hN2 : 2 ≤ N := le_trans hm hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    rw [qprod_succ α (by omega), mul_div_right_comm]
    have hstep := one_add_div_le_rpow hα hN2
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have hm1 : (m₀ : ℝ) - 1 ≠ 0 := by linarith
    have e2 : (((N : ℝ) - 1) / (m₀ - 1)) ^ α * ((N : ℝ) / (N - 1)) ^ α =
        ((((N + 1 : ℕ) : ℝ) - 1) / (m₀ - 1)) ^ α := by
      rw [← Real.mul_rpow (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith)]
      congr 1; push_cast; field_simp; ring
    rw [← e2]
    exact mul_le_mul (ih) hstep (by positivity)
      (Real.rpow_nonneg (by apply div_nonneg <;> linarith) _)

/-! ### Rising factorials -/

theorem rising_succ_shift (G : ℝ) (β : ℕ) :
    rising (G + 1) β * G = rising G β * (G + β) := by
  induction β with
  | zero => simp [rising]
  | succ b ih =>
    simp only [rising, prod_range_succ] at ih ⊢
    push_cast
    have : (∏ x ∈ range b, (G + 1 + x)) * (G + 1 + b) * G
        = ((∏ x ∈ range b, (G + 1 + x)) * G) * (G + 1 + b) := by ring
    rw [this, ih]; ring

theorem rising_one (β : ℕ) : rising 1 β = β.factorial := by
  induction β with
  | zero => simp [rising]
  | succ b ih =>
    rw [rising, prod_range_succ, ← rising, ih, Nat.factorial_succ]
    push_cast; ring

theorem rising_pos {G : ℝ} (hG : 0 < G) (β : ℕ) : 0 < rising G β :=
  prod_pos fun j _ => by positivity

theorem rising_mono {G H : ℝ} (hG : 0 ≤ G) (h : G ≤ H) (β : ℕ) : rising G β ≤ rising H β :=
  prod_le_prod₀ (fun j _ => by positivity) fun j _ => by linarith

theorem rising_le_pow {G : ℝ} (hG : 0 ≤ G) (β : ℕ) : rising G β ≤ (G + β) ^ β := by
  unfold rising
  calc ∏ j ∈ range β, (G + j) ≤ ∏ _j ∈ range β, (G + β) :=
        prod_le_prod₀ (fun j _ => by positivity) fun j hj => by
          have : (j : ℝ) ≤ β := by exact_mod_cast (mem_range.mp hj).le
          linarith
    _ = (G + β) ^ β := by rw [prod_const, card_range]

theorem pow_le_rising {G : ℝ} (hG : 0 ≤ G) (β : ℕ) : G ^ β ≤ rising G β := by
  unfold rising
  calc G ^ β = ∏ _j ∈ range β, G := by rw [prod_const, card_range]
    _ ≤ ∏ j ∈ range β, (G + j) := prod_le_prod₀ (fun _ _ => hG) fun j _ => by
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith

/-- `n ↦ R_β(n) / Q_α(n)` is nondecreasing on `n ≥ 1` when `α ≤ β`. -/
theorem rising_div_qprod_le_succ {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {n : ℕ}
    (hn : 1 ≤ n) :
    rising n β / qprod α n ≤ rising ((n + 1 : ℕ) : ℝ) β / qprod α (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ := qprod_pos hα n
  rw [qprod_succ α hn, div_le_div_iff₀ hQ (by positivity)]
  have hshift := rising_succ_shift (n : ℝ) β
  push_cast
  have hR := rising_pos (show (0 : ℝ) < n by linarith) β
  -- `R(n+1) = R(n) (n+β)/n ≥ R(n) (1 + α/n)`
  have key : rising (n : ℝ) β * (1 + α / n) ≤ rising ((n : ℝ) + 1) β := by
    have h1 : rising ((n : ℝ) + 1) β = rising (n : ℝ) β * ((n + β) / n) := by
      field_simp; linarith [hshift]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    rw [add_div, div_self (by linarith)]
    have := div_le_div_of_nonneg_right hαβ (show (0 : ℝ) ≤ n by linarith)
    linarith
  nlinarith

/-- For `1 ≤ n ≤ N`: `R_β(n)/Q_α(n) ≤ R_β(N)/Q_α(N)`. -/
theorem rising_div_qprod_mono {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {n N : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    rising n β / qprod α n ≤ rising N β / qprod α N := by
  induction hnN with
  | refl => exact le_rfl
  | @step M hM ih => exact ih.trans (rising_div_qprod_le_succ hα hαβ (le_trans hn hM))

/-! ### Binomial halving of the rising factorial -/

theorem descFactorial_mul_pow_le {G β j : ℕ} (hβ : 1 ≤ β) (hj : j ≤ β) (hG : β ≤ G + 1) :
    ((G.descFactorial j : ℕ) : ℝ) * ((G : ℝ) - β + 1) ^ (β - j) ≤ rising G β := by
  have h1 : ((G.descFactorial j : ℕ) : ℝ) ≤ (G : ℝ) ^ j := by
    exact_mod_cast Nat.descFactorial_le_pow G j
  have hG' : (β : ℝ) ≤ G + 1 := by exact_mod_cast hG
  have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have h2 : ((G : ℝ) - β + 1) ^ (β - j) ≤ (G : ℝ) ^ (β - j) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  calc ((G.descFactorial j : ℕ) : ℝ) * ((G : ℝ) - β + 1) ^ (β - j)
      ≤ (G : ℝ) ^ j * (G : ℝ) ^ (β - j) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (by positivity)
    _ = (G : ℝ) ^ β := by rw [← pow_add, Nat.add_sub_cancel' hj]
    _ ≤ rising G β := pow_le_rising (by positivity) β

theorem lah_coeff_le (β m : ℕ) :
    (β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) * 2 ^ m ≤ (2 * (β : ℝ) ^ 2) ^ m / m.factorial := by
  have h1 : (β.choose m : ℝ) ≤ (β : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m β
  have h2 : ((β - 1).descFactorial m : ℝ) ≤ (β : ℝ) ^ m := by
    have : ((β - 1).descFactorial m : ℝ) ≤ ((β - 1 : ℕ) : ℝ) ^ m := by
      exact_mod_cast Nat.descFactorial_le_pow (β - 1) m
    refine this.trans (pow_le_pow_left₀ (by positivity) ?_ m)
    exact_mod_cast Nat.sub_le β 1
  calc (β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) * 2 ^ m
      ≤ ((β : ℝ) ^ m / m.factorial) * (β : ℝ) ^ m * 2 ^ m := by gcongr
    _ = (2 * (β : ℝ) ^ 2) ^ m / m.factorial := by
        rw [mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]; ring

/-- The rising-factorial moment after binomial halving:
`∑_k C(β,k) (β-1)^{(β-k)} G^{(k)} 2^{-k} ≤ 2^{-β} R_β(G) exp(2β²/(G-β+1))` for `G ≥ β`. -/
theorem halving_moment_le {G β : ℕ} (hβ : 1 ≤ β) (hG : β ≤ G) :
    ∑ k ∈ range (β + 1), (β.choose k : ℝ) * ((β - 1).descFactorial (β - k) : ℝ) *
        ((G.descFactorial k : ℕ) : ℝ) * (1 / 2) ^ k ≤
      (1 / 2) ^ β * rising G β * Real.exp (2 * (β : ℝ) ^ 2 / ((G : ℝ) - β + 1)) := by
  have hG' : (β : ℝ) ≤ G := by exact_mod_cast hG
  set y : ℝ := 1 / ((G : ℝ) - β + 1) with hy
  have hypos : 0 < (G : ℝ) - β + 1 := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hR0 : 0 ≤ rising G β := rising_nonneg (by positivity) β
  -- reflect the sum: `k = β - m`
  rw [← sum_range_reflect]
  have hterm : ∀ m ∈ range (β + 1),
      (β.choose (β + 1 - 1 - m) : ℝ) * ((β - 1).descFactorial (β - (β + 1 - 1 - m)) : ℝ) *
        ((G.descFactorial (β + 1 - 1 - m) : ℕ) : ℝ) * (1 / 2) ^ (β + 1 - 1 - m) ≤
      (1 / 2) ^ β * rising G β * ((2 * (β : ℝ) ^ 2 * y) ^ m / m.factorial) := by
    intro m hm
    have hmβ : m ≤ β := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e1 : β + 1 - 1 - m = β - m := by omega
    have e2 : β - (β - m) = m := by omega
    rw [e1, e2, Nat.choose_symm hmβ]
    have hD := descFactorial_mul_pow_le (G := G) (β := β) (j := β - m) hβ (by omega) (by omega)
    rw [Nat.sub_sub_self hmβ] at hD
    -- `G^{(β-m)} ≤ R_β(G) y^m`
    have hD' : ((G.descFactorial (β - m) : ℕ) : ℝ) ≤ rising G β * y ^ m := by
      have hp : 0 < ((G : ℝ) - β + 1) ^ m := pow_pos hypos m
      rw [hy, one_div_pow, ← div_eq_mul_one_div, le_div_iff₀ hp]
      exact hD
    have hL := lah_coeff_le β m
    have hhalf : (1 / 2 : ℝ) ^ (β - m) = (1 / 2) ^ β * 2 ^ m := by
      rw [show (1 / 2 : ℝ) ^ β = (1 / 2) ^ (β - m) * (1 / 2) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hmβ]]
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [hhalf]
    have hc0 : (0 : ℝ) ≤ (β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) := by positivity
    calc (β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) *
          ((G.descFactorial (β - m) : ℕ) : ℝ) * ((1 / 2) ^ β * 2 ^ m)
        ≤ (β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) * (rising G β * y ^ m) *
            ((1 / 2) ^ β * 2 ^ m) := by gcongr
      _ = (1 / 2) ^ β * rising G β *
            (((β.choose m : ℝ) * ((β - 1).descFactorial m : ℝ) * 2 ^ m) * y ^ m) := by ring
      _ ≤ (1 / 2) ^ β * rising G β * ((2 * (β : ℝ) ^ 2) ^ m / m.factorial * y ^ m) := by
          gcongr
      _ = (1 / 2) ^ β * rising G β * ((2 * (β : ℝ) ^ 2 * y) ^ m / m.factorial) := by
          rw [mul_pow]; ring
  calc _ ≤ ∑ m ∈ range (β + 1), (1 / 2) ^ β * rising G β *
          ((2 * (β : ℝ) ^ 2 * y) ^ m / m.factorial) := sum_le_sum hterm
    _ = (1 / 2) ^ β * rising G β * ∑ m ∈ range (β + 1), (2 * (β : ℝ) ^ 2 * y) ^ m / m.factorial := by
        rw [mul_sum]
    _ ≤ (1 / 2) ^ β * rising G β * Real.exp (2 * (β : ℝ) ^ 2 * y) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ = (1 / 2) ^ β * rising G β * Real.exp (2 * (β : ℝ) ^ 2 / ((G : ℝ) - β + 1)) := by
        rw [hy]; ring_nf

end StochasticCorrectorProofs
