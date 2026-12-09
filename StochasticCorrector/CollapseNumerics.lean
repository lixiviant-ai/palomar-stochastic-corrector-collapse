module

public import Mathlib

/-!
# Numerical facts for the collapse theorem

Every inequality below follows from `β ≥ 3`, `N ≥ 2` and `726 β³ log N ≤ N`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Real

/-- Concavity of the logarithm: `z log 2 ≤ log (1 + z)` on `[0, 1]`. -/
theorem mul_log_two_le_log_one_add {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    z * Real.log 2 ≤ Real.log (1 + z) := by
  have hc := (strictConcaveOn_log_Ioi).concaveOn
  have := hc.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos)
    (by linarith : (0 : ℝ) ≤ 1 - z) h0 (by ring : (1 - z) + z = 1)
  simp only [Real.log_one, mul_zero, zero_add, smul_eq_mul, mul_one] at this
  convert this using 2; ring

theorem log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

theorem exp_small_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at this; linarith [this.2]

variable {β : ℕ} {N : ℝ}

/-- Standing hypotheses of the collapse numerics. -/
structure CollapseNum (β : ℕ) (N : ℝ) : Prop where
  hβ : 3 ≤ β
  hN2 : 2 ≤ N
  hN : 726 * (β : ℝ) ^ 3 * Real.log N ≤ N

namespace CollapseNum

variable (h : CollapseNum β N)
include h

theorem beta_ge : (3 : ℝ) ≤ β := by exact_mod_cast h.hβ

theorem logN_pos : 0 < Real.log N := Real.log_pos (by linarith [h.hN2])

theorem N_pos : 0 < N := by linarith [h.hN2]

theorem beta3_ge : (27 : ℝ) ≤ (β : ℝ) ^ 3 := by
  have := h.beta_ge; nlinarith [sq_nonneg ((β : ℝ) - 3)]

theorem N_ge_three : 3 ≤ N := by
  by_contra hlt
  push Not at hlt
  have hl : 0.6931 < Real.log N := lt_of_lt_of_le log_two_gt
    (Real.log_le_log (by norm_num) h.hN2)
  have := h.hN
  have h27 := h.beta3_ge
  nlinarith

theorem logN_ge_one : 1 ≤ Real.log N := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, h.N_ge_three])

/-- `c β^k log N ≤ N` for the exponents used below (`k ≤ 3`, `c β^k ≤ 726 β^3`). -/
theorem le_N_of {c : ℝ} (hc : c ≤ 726 * (β : ℝ) ^ 3) : c * Real.log N ≤ N :=
  le_trans (mul_le_mul_of_nonneg_right hc h.logN_pos.le) h.hN

theorem lin_le (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b / 3 ≤ 726 * 9) :
    (a * β + b) * Real.log N ≤ N := by
  refine h.le_N_of ?_
  have h3 := h.beta_ge
  have hb3 : (β : ℝ) ^ 3 = β * β * β := by ring
  rw [hb3]
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ β * β by positivity),
    mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ β by positivity)]

/-- `β² / N ≤ log 2`, hence `(1 + β/N)^β ≤ 2`. -/
theorem one_add_pow_le_two : (1 + (β : ℝ) / N) ^ β ≤ 2 := by
  have hNpos := h.N_pos
  have hb := h.beta_ge
  have hsq : (β : ℝ) ^ 2 / N ≤ Real.log 2 := by
    rw [div_le_iff₀ hNpos]
    have h1 : (β : ℝ) ^ 2 * 1 ≤ 726 * (β : ℝ) ^ 3 * Real.log N * 0.6931 := by
      have := h.logN_ge_one
      have : (β : ℝ) ^ 2 ≤ (β : ℝ) ^ 3 := by nlinarith [sq_nonneg (β : ℝ)]
      nlinarith [sq_nonneg (β : ℝ)]
    nlinarith [h.hN, log_two_gt]
  calc (1 + (β : ℝ) / N) ^ β ≤ Real.exp ((β : ℝ) / N) ^ β :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((β : ℝ) / N)]) β
    _ = Real.exp ((β : ℝ) ^ 2 / N) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hsq
    _ = 2 := Real.exp_log (by norm_num)

/-- `(N + β)^β ≤ 2 N^β`. -/
theorem add_pow_le : (N + β) ^ β ≤ 2 * N ^ β := by
  have hNpos := h.N_pos
  have e : (N + β) ^ β = N ^ β * (1 + (β : ℝ) / N) ^ β := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  nlinarith [h.one_add_pow_le_two, pow_pos hNpos β]

/-- `N^k = exp(k log N)`. -/
theorem pow_eq_exp (k : ℕ) : N ^ k = Real.exp (k * Real.log N) := by
  rw [Real.exp_nat_mul, Real.exp_log h.N_pos]

theorem N_ge_big : 19602 ≤ N := by
  have := mul_le_mul h.beta3_ge h.logN_ge_one (by norm_num) (by positivity)
  linarith [h.hN]

/-- The washout rate parameter `z = 4 J log N / (N log 2)` is at most one (`J = 2β+2`). -/
theorem z_cond : 4 * (2 * (β : ℝ) + 2) * Real.log N ≤ N * Real.log 2 := by
  have h1 := h.lin_le 12 12 (by norm_num) (by norm_num) (by norm_num)
  have hl := h.logN_pos
  have h2 : 4 * (2 * (β : ℝ) + 2) * Real.log N ≤ 0.6931 * ((12 * β + 12) * Real.log N) := by
    nlinarith [h.beta_ge]
  nlinarith [log_two_gt, h.N_pos]

/-- Gene-rich threshold: if `324 β³ log N ≤ X` then `21 β² ≤ X log 2 / (4 (2β+2) log N)`. -/
theorem rich_threshold {X : ℝ} (hX : 324 * (β : ℝ) ^ 3 * Real.log N ≤ X) :
    21 * (β : ℝ) ^ 2 ≤ X * Real.log 2 / (4 * (2 * (β : ℝ) + 2) * Real.log N) := by
  have hl := h.logN_pos
  have hb := h.beta_ge
  rw [le_div_iff₀ (by positivity)]
  have h1 : 324 * (β : ℝ) ^ 3 * Real.log N * 0.6931 ≤ X * Real.log 2 :=
    mul_le_mul hX log_two_gt.le (by norm_num) (le_trans (by positivity) hX)
  have h2 : 3 * ((β : ℝ) ^ 2 * Real.log N) ≤ (β : ℝ) ^ 3 * Real.log N := by
    have : (β : ℝ) ^ 3 = β * β ^ 2 := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  nlinarith

/-- Oversized tail: `(3β+6) log N ≤ N/8`. -/
theorem tail_cond : (3 * (β : ℝ) + 6) * Real.log N ≤ N / 8 := by
  have := h.lin_le 24 48 (by norm_num) (by norm_num) (by norm_num)
  nlinarith [h.logN_pos]

/-- Small-daughter cut. With `s² N = 8(β+4) log N` and `a = N(1/2 - s/4)`: `1 ≤ a < N` and
`(N - 1)/⌊a⌋ ≤ 2 exp(0.1/β)`. -/
theorem cut_bounds {s a : ℝ} (hs0 : 0 ≤ s) (hs : s ^ 2 * N = 8 * ((β : ℝ) + 4) * Real.log N)
    (ha : a = N * (1 / 2 - s / 4)) :
    1 ≤ a ∧ a < N ∧ (N - 1) / (⌊a⌋₊ : ℝ) ≤ 2 * Real.exp (0.1 / β) := by
  have hb := h.beta_ge
  have hNpos := h.N_pos
  have hNbig := h.N_ge_big
  have hl := h.logN_pos
  -- `(β s)² ≤ 0.0258`
  have hbs2 : ((β : ℝ) * s) ^ 2 * N ≤ 0.0258 * N := by
    have e : ((β : ℝ) * s) ^ 2 * N = (β : ℝ) ^ 2 * (s ^ 2 * N) := by ring
    rw [e, hs]
    have h1 : (β : ℝ) ^ 2 * (8 * ((β : ℝ) + 4) * Real.log N) ≤
        56 / 3 * ((β : ℝ) ^ 3 * Real.log N) := by
      have : (β : ℝ) ^ 2 * ((β : ℝ) + 4) ≤ 7 / 3 * (β : ℝ) ^ 3 := by nlinarith [sq_nonneg (β : ℝ)]
      nlinarith
    nlinarith [h.hN]
  have hbs2' : ((β : ℝ) * s) ^ 2 ≤ 0.0258 := le_of_mul_le_mul_right hbs2 hNpos
  have hbs : (β : ℝ) * s ≤ 0.161 := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ β) hs0]
  have hs1 : s ≤ 0.0537 := by nlinarith
  -- `β ≤ N / 6534`
  have hβN : (β : ℝ) * 6534 ≤ N := by
    have : (β : ℝ) * 9 ≤ (β : ℝ) ^ 3 := by nlinarith [sq_nonneg ((β : ℝ) - 3)]
    nlinarith [h.hN, h.logN_ge_one]
  have hNs : N * s ≤ N * 0.0537 := mul_le_mul_of_nonneg_left hs1 hNpos.le
  have hNbs : N * ((β : ℝ) * s) ≤ N * 0.161 := mul_le_mul_of_nonneg_left hbs hNpos.le
  have hNs0 : 0 ≤ N * s := mul_nonneg hNpos.le hs0
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  have haN : a < N := by rw [ha]; nlinarith
  refine ⟨ha1, haN, ?_⟩
  have hfl : a - 1 < (⌊a⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one a]
  have hfl0 : 0 < a - 1 := by
    -- `a ≥ N/2 - N s/4 ≥ 0.48 N`
    rw [ha]; nlinarith
  have hflpos : (0 : ℝ) < ⌊a⌋₊ := lt_trans hfl0 hfl
  rw [div_le_iff₀ hflpos]
  have hexp : 1 + 0.1 / (β : ℝ) ≤ Real.exp (0.1 / β) := by
    linarith [Real.add_one_le_exp (0.1 / (β : ℝ))]
  -- `N ≤ 2 (1 + 0.1/β) (a - 1)`
  have hbpos : (0 : ℝ) < β := by linarith
  have key' : N * β ≤ 2 * ((β : ℝ) + 0.1) * (a - 1) := by
    rw [ha]
    -- `2(β + 0.1)(a - 1) - β N = 0.1 N - (β+0.1)(N s/2 + 2) ≥ 0`
    have e : 2 * ((β : ℝ) + 0.1) * (N * (1 / 2 - s / 4) - 1) - N * β =
        0.1 * N - (N * ((β : ℝ) * s)) / 2 - 0.05 * (N * s) - 2 * β - 0.2 := by ring
    linarith
  have key : N ≤ 2 * (1 + 0.1 / (β : ℝ)) * (a - 1) := by
    have e : 2 * (1 + 0.1 / (β : ℝ)) * (a - 1) = 2 * ((β : ℝ) + 0.1) * (a - 1) / β := by
      field_simp
    rw [e, le_div_iff₀ hbpos]; linarith
  have hpos : 0 ≤ 1 + 0.1 / (β : ℝ) := by positivity
  calc N - 1 ≤ N := by linarith
    _ ≤ 2 * (1 + 0.1 / (β : ℝ)) * (a - 1) := key
    _ ≤ 2 * Real.exp (0.1 / β) * ⌊a⌋₊ := by
        apply mul_le_mul (by linarith) hfl.le hfl0.le (by positivity)

omit h in
/-- The main halving factor: `(1/2)^β e^{0.1} 2^α e^{0.1} ≤ 0.31` when `α ≤ β - 2`. -/
theorem main_factor {α : ℝ} (hαβ : α ≤ (β : ℝ) - 2) :
    (1 / 2 : ℝ) ^ β * Real.exp 0.1 * ((2 : ℝ) ^ α * Real.exp 0.1) ≤ 0.31 := by
  have he : Real.exp 0.1 ≤ 1.11 := by
    have := exp_small_le (x := 0.1) (by norm_num) (by norm_num); norm_num at this ⊢; linarith
  have h2 : (2 : ℝ) ^ α ≤ 2 ^ β / 4 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ ((β : ℝ) - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hαβ
      _ = 2 ^ β / 4 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_two]; norm_num
  have hhalf : (1 / 2 : ℝ) ^ β * 2 ^ β = 1 := by rw [← mul_pow]; norm_num
  have hp : 0 ≤ (1 / 2 : ℝ) ^ β := by positivity
  have he0 : 0 ≤ Real.exp 0.1 := (Real.exp_pos _).le
  have h2a : 0 ≤ (2 : ℝ) ^ α := by positivity
  calc (1 / 2 : ℝ) ^ β * Real.exp 0.1 * ((2 : ℝ) ^ α * Real.exp 0.1)
      ≤ (1 / 2 : ℝ) ^ β * 1.11 * (2 ^ β / 4 * 1.11) := by gcongr
    _ = ((1 / 2 : ℝ) ^ β * 2 ^ β) * (1.11 * 1.11 / 4) := by ring
    _ ≤ 0.31 := by rw [hhalf]; norm_num

end CollapseNum

end StochasticCorrectorProofs
