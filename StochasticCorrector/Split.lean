module

public import StochasticCorrector.Defs

/-!
# Binomial division

Sums against `splitProb y` factor over species. We derive the probability that a daughter is
viable, Chernoff bounds for the daughter's size, and the rising-factorial moment of its gene count.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Polynomial

set_option linter.unusedSimpArgs false

variable {g : ℕ}

/-- The finite box of daughter compositions `z ≤ y`. -/
def box (y : Comp g) : Finset (Comp g) := Fintype.piFinset fun s => range (y s + 1)

theorem splitProb_nonneg (y z : Comp g) : 0 ≤ splitProb y z :=
  prod_nonneg fun s _ => by positivity

theorem splitProb_eq_zero_of_not_mem {y z : Comp g} (hz : z ∉ box y) : splitProb y z = 0 := by
  simp only [box, Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hz
  obtain ⟨s, hs⟩ := hz
  unfold splitProb
  refine prod_eq_zero (mem_univ s) ?_
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Sums of products against `splitProb` factor over species. -/
theorem sum_splitProb_prod (y : Comp g) (f : Species g → ℕ → ℝ) :
    ∑ z ∈ box y, splitProb y z * ∏ s, f s (z s) =
      ∏ s, ∑ k ∈ range (y s + 1), ((y s).choose k : ℝ) / 2 ^ (y s) * f s k := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold splitProb
  rw [← prod_mul_distrib]

/-- One species: `∑_{k ≤ n} C(n,k)/2^n = 1`. -/
theorem sum_binom_half (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) / 2 ^ n = 1 := by
  rw [← sum_div]
  have : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  rw [this]; field_simp

/-- `splitProb y` is a probability distribution on the box. -/
theorem sum_splitProb (y : Comp g) : ∑ z ∈ box y, splitProb y z = 1 := by
  have := sum_splitProb_prod y (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at this
  rw [this]
  exact prod_eq_one fun s _ => sum_binom_half (y s)

/-- One species, at least one copy: `∑_{1 ≤ k ≤ n} C(n,k)/2^n = 1 - 2^{-n}`. -/
theorem sum_binom_half_pos (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) / 2 ^ n * (if 0 < k then 1 else 0) = 1 - (1 / 2) ^ n := by
  have h := sum_binom_half n
  rw [sum_range_succ'] at h ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one, lt_self_iff_false, ite_false, mul_zero,
    add_zero, Nat.succ_pos, ite_true, mul_one] at h ⊢
  rw [one_div_pow]; linarith

/-- Probability that a daughter is viable: `∏ᵢ (1 - 2^{-yᵢ})`. -/
theorem sum_splitProb_viable (y : Comp g) :
    ∑ z ∈ box y, splitProb y z * (if Viable z then 1 else 0) = ∏ i, (1 - (1 / 2 : ℝ) ^ y (some i)) := by
  have hv : ∀ z : Comp g, (if Viable z then (1 : ℝ) else 0) =
      ∏ s, (fun (s : Species g) (k : ℕ) => if s.isSome then (if 0 < k then (1 : ℝ) else 0) else 1)
        s (z s) := by
    intro z
    rw [Fintype.prod_option]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.isSome_some, ite_true,
      one_mul]
    by_cases h : Viable z
    · rw [ite_eq_left h]; exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      unfold Viable at h; push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right (by omega))).symm
  simp only [hv]
  rw [sum_splitProb_prod (f := fun (s : Species g) (k : ℕ) =>
    if s.isSome then (if 0 < k then (1 : ℝ) else 0) else 1), Fintype.prod_option]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, mul_one, sum_binom_half, one_mul,
    Option.isSome_some, ite_true]
  exact prod_congr rfl fun i _ => sum_binom_half_pos _

/-! ### Chernoff bounds for the daughter's size -/

theorem sum_splitProb_exp (y : Comp g) (s : ℝ) :
    ∑ z ∈ box y, splitProb y z * Real.exp (s * total z) =
      ((1 + Real.exp s) / 2) ^ total y := by
  have hz : ∀ z : Comp g, Real.exp (s * total z) =
      ∏ t, (fun (_ : Species g) (k : ℕ) => Real.exp s ^ k) t (z t) := by
    intro z
    simp only [total, Nat.cast_sum, mul_sum, Real.exp_sum, ← Real.exp_nat_mul]
    exact prod_congr rfl fun t _ => by ring_nf
  simp only [hz]
  rw [sum_splitProb_prod, total, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun t _ => ?_
  have : ∑ k ∈ range (y t + 1), ((y t).choose k : ℝ) / 2 ^ (y t) * Real.exp s ^ k =
      (∑ k ∈ range (y t + 1), Real.exp s ^ k * 1 ^ (y t - k) * ((y t).choose k : ℝ)) / 2 ^ (y t) := by
    rw [sum_div]; refine sum_congr rfl fun k _ => by ring
  rw [this, ← add_pow, div_pow, add_comm]

/-- The moment generating factor `(1 + e^{-s})/2 = e^{-s/2} cosh(s/2) ≤ exp(-s/2 + s²/8)`. -/
theorem half_one_add_exp_le (s : ℝ) : (1 + Real.exp s) / 2 ≤ Real.exp (s / 2 + s ^ 2 / 8) := by
  have hc := Real.cosh_le_exp_half_sq (s / 2)
  have e : (1 + Real.exp s) / 2 = Real.exp (s / 2) * Real.cosh (s / 2) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(1 : ℝ) / 2) * h1 - (1 / 2) * h2
  rw [e, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  convert hc using 2; ring

/-- Lower tail: `P(n' ≤ a) ≤ exp(s (a - N/2) + N s²/8)` for every `s ≥ 0`, with `N = total y`. -/
theorem splitProb_lower_tail (y : Comp g) (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ z ∈ box y, splitProb y z * (if (total z : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (s * (a - total y / 2) + total y * s ^ 2 / 8) := by
  calc ∑ z ∈ box y, splitProb y z * (if (total z : ℝ) ≤ a then 1 else 0)
      ≤ ∑ z ∈ box y, splitProb y z * (Real.exp (s * a) * Real.exp (-s * total z)) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (splitProb_nonneg y z)
        split_ifs with h
        · rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
        · positivity
    _ = Real.exp (s * a) * ((1 + Real.exp (-s)) / 2) ^ total y := by
        rw [← sum_splitProb_exp, mul_sum]; refine sum_congr rfl fun z _ => by ring
    _ ≤ Real.exp (s * a) * Real.exp (-s / 2 + (-s) ^ 2 / 8) ^ total y :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (half_one_add_exp_le _) _)
          (Real.exp_pos _).le
    _ = Real.exp (s * (a - total y / 2) + total y * s ^ 2 / 8) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- Upper tail: `P(n' ≥ b) ≤ exp(-s (b - N/2) + N s²/8)` for every `s ≥ 0`. -/
theorem splitProb_upper_tail (y : Comp g) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ z ∈ box y, splitProb y z * (if b ≤ (total z : ℝ) then 1 else 0) ≤
      Real.exp (-s * (b - total y / 2) + total y * s ^ 2 / 8) := by
  calc ∑ z ∈ box y, splitProb y z * (if b ≤ (total z : ℝ) then 1 else 0)
      ≤ ∑ z ∈ box y, splitProb y z * (Real.exp (-s * b) * Real.exp (s * total z)) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (splitProb_nonneg y z)
        split_ifs with h
        · rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
        · positivity
    _ = Real.exp (-s * b) * ((1 + Real.exp s) / 2) ^ total y := by
        rw [← sum_splitProb_exp, mul_sum]; refine sum_congr rfl fun z _ => by ring
    _ ≤ Real.exp (-s * b) * Real.exp (s / 2 + s ^ 2 / 8) ^ total y :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (half_one_add_exp_le _) _)
          (Real.exp_pos _).le
    _ = Real.exp (-s * (b - total y / 2) + total y * s ^ 2 / 8) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-! ### Rising-factorial moment of the daughter's gene count -/

/-- Rising factorial `R_β(G) = G (G+1) ⋯ (G+β-1)`. -/
def rising (G : ℝ) (β : ℕ) : ℝ := ∏ j ∈ range β, (G + j)

theorem rising_nonneg {G : ℝ} (hG : 0 ≤ G) (β : ℕ) : 0 ≤ rising G β :=
  prod_nonneg fun j _ => by positivity

theorem rising_natCast (k β : ℕ) : rising (k : ℝ) β = ((k + β - 1).descFactorial β : ℝ) := by
  induction β with
  | zero => simp [rising]
  | succ b ih =>
    rw [rising, prod_range_succ, ← rising, ih]
    rcases Nat.eq_zero_or_pos (k + b) with h | h
    · have hk : k = 0 := by omega
      have hb : b = 0 := by omega
      subst hk hb; simp
    · rw [show k + (b + 1) - 1 = (k + b - 1) + 1 by omega, Nat.succ_descFactorial_succ]
      push_cast
      rw [show ((k + b - 1 : ℕ) : ℝ) + 1 = k + b by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
      ring

/-- Generating polynomial of the daughter's gene count. -/
theorem sum_splitProb_X_pow (y : Comp g) :
    ∑ z ∈ box y, Polynomial.C (splitProb y z) * X ^ geneTotal z =
      Polynomial.C ((1 / 2 : ℝ) ^ geneTotal y) * (X + 1) ^ geneTotal y := by
  have hz : ∀ z : Comp g, Polynomial.C (splitProb y z) * (X : ℝ[X]) ^ geneTotal z =
      ∏ s, (fun (s : Species g) (k : ℕ) =>
        Polynomial.C (((y s).choose k : ℝ) / 2 ^ (y s)) * (if s.isSome then X ^ k else 1)) s (z s) := by
    intro z
    rw [prod_mul_distrib, splitProb, ← map_prod, Fintype.prod_option, Fintype.prod_option]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, Option.isSome_some,
      ite_true, geneTotal, prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl fun z _ => hz z, box, ← prod_univ_sum (fun s => range (y s + 1))
    (fun (s : Species g) (k : ℕ) =>
      Polynomial.C (((y s).choose k : ℝ) / 2 ^ (y s)) * (if s.isSome then X ^ k else 1)),
    Fintype.prod_option]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, mul_one, Option.isSome_some, ite_true]
  have h0 : ∑ k ∈ range (y none + 1), Polynomial.C (((y none).choose k : ℝ) / 2 ^ (y none)) = 1 := by
    rw [← map_sum, sum_binom_half, map_one]
  rw [h0, one_mul]
  have h1 : ∀ i : Fin g, ∑ k ∈ range (y (some i) + 1),
      Polynomial.C (((y (some i)).choose k : ℝ) / 2 ^ (y (some i))) * X ^ k =
      Polynomial.C ((1 / 2 : ℝ) ^ y (some i)) * (X + 1) ^ y (some i) := by
    intro i
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, div_eq_mul_inv, ← one_div, one_div_pow, map_mul, map_natCast]
    ring
  rw [prod_congr rfl fun i _ => h1 i, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum]
  rfl

/-- Exact rising-factorial moment of the daughter's gene count `G'`:
`E[R_β(G')] = ∑_{k ≤ β} C(β,k) (β-1)^{(β-k)} G^{(k)} 2^{-k}` (falling factorials). -/
theorem sum_splitProb_rising (y : Comp g) (β : ℕ) (hβ : 1 ≤ β) :
    ∑ z ∈ box y, splitProb y z * rising (geneTotal z) β =
      ∑ k ∈ range (β + 1), (β.choose k : ℝ) * ((β - 1).descFactorial (β - k) : ℝ) *
        ((geneTotal y).descFactorial k : ℝ) * (1 / 2) ^ k := by
  -- evaluate the `β`-th derivative of `X^{β-1} ∑ C(p_z) X^{G'_z}` at `1` in two ways
  have key := congrArg (fun P : ℝ[X] => (derivative^[β] (X ^ (β - 1) * P)).eval 1)
    (sum_splitProb_X_pow y)
  beta_reduce at key
  have lhs : (derivative^[β] (X ^ (β - 1) *
      ∑ z ∈ box y, Polynomial.C (splitProb y z) * X ^ geneTotal z)).eval 1 =
      ∑ z ∈ box y, splitProb y z * rising (geneTotal z) β := by
    rw [mul_sum, iterate_derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun z _ => ?_
    rw [show (X : ℝ[X]) ^ (β - 1) * (Polynomial.C (splitProb y z) * X ^ geneTotal z) =
        Polynomial.C (splitProb y z) * X ^ (geneTotal z + β - 1) by
          rw [mul_left_comm, ← pow_add]; congr 2; omega]
    rw [iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_X_pow_eq_natCast_mul,
      eval_mul, eval_natCast, eval_pow, eval_X, one_pow, mul_one, rising_natCast]
  rw [lhs] at key
  rw [key, mul_left_comm, iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_mul,
    eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ β := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [eval_smul, eval_mul, iterate_derivative_X_pow_eq_natCast_mul,
    show (X + 1 : ℝ[X]) = X + Polynomial.C 1 by rw [map_one], iterate_derivative_X_add_pow]
  simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_add, eval_C, one_pow, mul_one,
    eval_smul, smul_eq_mul, nsmul_eq_mul]
  rcases Nat.lt_or_ge (geneTotal y) k with hlt | hge
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp
  · have h2 : ((1 / 2 : ℝ) ^ geneTotal y) * (1 + 1 : ℝ) ^ (geneTotal y - k) = (1 / 2) ^ k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
      rw [hm, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [← h2]
    ring

end StochasticCorrectorProofs
