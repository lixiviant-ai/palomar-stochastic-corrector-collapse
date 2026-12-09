module

public import StochasticCorrector.CollapseCore
public import StochasticCorrector.CollapseNumerics

/-!
# Row estimates for the collapse theorem

`dsum v y` is the expected test weight of one viable daughter of a mother `y`. A newborn's row of
the renewal operator is `2 ∑_y A(x,y) dsum(y)`. Gene-rich mothers are controlled by binomial
halving, gene-poor ones by the washout discount.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

variable {g : ℕ}

/-- Expected test weight of one viable daughter of the mother `y`. -/
def dsum (α : ℝ) (β N : ℕ) (L : ℝ) (y : Comp g) : ℝ :=
  ∑ z ∈ box y, splitProb y z * (if Viable z then vfun α β N L z else 0)

theorem vfun_nonneg {α : ℝ} (hα : 0 ≤ α) (β N : ℕ) {L : ℝ} (hL : 0 ≤ L) (z : Comp g) :
    0 ≤ vfun α β N L z := by
  have := wfun_nonneg hα β z
  unfold vfun; split_ifs <;> positivity

theorem vfun_pos (hg : 0 < g) {α : ℝ} (hα : 0 ≤ α) (β N : ℕ) {L : ℝ} (hL : 0 < L) (z : Comp g) :
    0 < vfun α β N L z := by
  unfold vfun
  split_ifs with h1
  · exact lt_of_lt_of_le (div_pos (by exact_mod_cast β.factorial_pos) (qprod_pos hα N))
      (wfun_ge_min (β := β) hg hα h1.1 h1.2)
  · exact mul_pos hL (lt_of_lt_of_le (div_pos (by exact_mod_cast β.factorial_pos)
      (qprod_pos hα N)) (wfun_ge_min (β := β) hg hα h1.1 h1.2))
  · exact one_pos

theorem dsum_nonneg {α : ℝ} (hα : 0 ≤ α) (β N : ℕ) {L : ℝ} (hL : 0 ≤ L) (y : Comp g) :
    0 ≤ dsum α β N L y :=
  sum_nonneg fun z _ => mul_nonneg (splitProb_nonneg y z)
    (by split_ifs; exacts [vfun_nonneg hα β N hL z, le_rfl])

/-- Gene-poor (and every) mother: `dsum ≤ wmax (1 + L e^{-N/8})`. -/
theorem dsum_le_poor {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hαβ : α ≤ β) {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {y : Comp g} (hy : total y = N) :
    dsum α β N L y ≤
      rising N β / qprod α N + L * (rising N β / qprod α N) * Real.exp (-(N : ℝ) / 8) := by
  have hwmax : 0 ≤ rising N β / qprod α N :=
    div_nonneg (rising_nonneg (by positivity) β) (qprod_pos hα N).le
  have hup : ∑ z ∈ box y, splitProb y z * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) ≤
      Real.exp (-(N : ℝ) / 8) :=
    (splitProb_upper_tail y (3 * (N : ℝ) / 4) zero_le_one).trans_eq (by rw [hy]; congr 1; ring)
  have := mul_le_mul_of_nonneg_left hup (mul_nonneg hL hwmax)
  exact (mother_sum_le_crude hα hαβ hL hy).trans (by linarith)

/-- Gene-rich mother: binomial halving of the rising factorial. -/
theorem dsum_le_rich {α : ℝ} (hα : 0 ≤ α) {β : ℕ} (hβ : 1 ≤ β) (hαβ : α ≤ β) {N : ℕ}
    {L a s : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hs : 0 ≤ s) {y : Comp g} (hy : total y = N)
    (hβG : β ≤ geneTotal y) (hlah : 2 * (β : ℝ) ^ 2 / ((geneTotal y : ℝ) - β + 1) ≤ 0.1) :
    dsum α β N L y ≤
      rising N β / qprod α N * Real.exp (s * (a - N / 2) + N * s ^ 2 / 8) +
      (1 / 2) ^ β * Real.exp 0.1 * (qprod α N / qprod α (⌊a⌋₊ + 1)) * wfun α β y +
      L * (rising N β / qprod α N) * Real.exp (-(N : ℝ) / 8) := by
  have hwmax : 0 ≤ rising N β / qprod α N :=
    div_nonneg (rising_nonneg (by positivity) β) (qprod_pos hα N).le
  have hlow : ∑ z ∈ box y, splitProb y z * (if (total z : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (s * (a - N / 2) + N * s ^ 2 / 8) :=
    (splitProb_lower_tail y a hs).trans_eq (by rw [hy])
  have hup : ∑ z ∈ box y, splitProb y z * (if 3 * (N : ℝ) / 4 ≤ total z then 1 else 0) ≤
      Real.exp (-(N : ℝ) / 8) :=
    (splitProb_upper_tail y (3 * (N : ℝ) / 4) zero_le_one).trans_eq (by rw [hy]; congr 1; ring)
  have hmom : ∑ z ∈ box y, splitProb y z * rising (geneTotal z) β ≤
      (1 / 2) ^ β * rising (geneTotal y) β * Real.exp 0.1 := by
    rw [sum_splitProb_rising y β hβ]
    refine (halving_moment_le hβ hβG).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlah)
      (mul_nonneg (by positivity) (rising_nonneg (by positivity) β))
  have hQm := qprod_pos hα (⌊a⌋₊ + 1)
  have hQN := qprod_pos hα N
  have e : (1 / 2) ^ β * Real.exp 0.1 * (qprod α N / qprod α (⌊a⌋₊ + 1)) * wfun α β y =
      (1 / 2) ^ β * rising (geneTotal y) β * Real.exp 0.1 / qprod α (⌊a⌋₊ + 1) := by
    unfold wfun; rw [hy]; field_simp
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hlow hwmax
  have h2 := div_le_div_of_nonneg_right hmom hQm.le
  have h3 := mul_le_mul_of_nonneg_left hup (mul_nonneg hL hwmax)
  exact (mother_sum_le hα hαβ hL ha hy).trans (by linarith)

/-- Generic row estimate. Gene-rich mothers (`D ≤ G`) contribute `ε + c w`, gene-poor mothers
contribute at most `B` but carry the discount `η`. The weight `w` is a supermartingale over the
cycle. -/
theorem row_bound {rate : Comp g → Species g → ℝ} (hrate : ∀ x s, 0 ≤ rate x s) {N : ℕ} {r : ℝ}
    (hr : 0 ≤ r) {x : Comp g} (hxN : total x ≤ N) (S w : Comp g → ℝ) (_hS0 : ∀ y, 0 ≤ S y)
    (hw : ∀ y, 0 ≤ w y) {D ε c B η : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hsup : ∀ T : Finset (Comp g), ∑ y ∈ T, cycleKernel rate N r x y * w y ≤ w x)
    (hrich : ∀ y : Comp g, total y = N → D ≤ geneTotal y → S y ≤ ε + c * w y)
    (hpoor : ∀ y : Comp g, total y = N → S y ≤ B)
    (hdisc : ∀ y : Comp g, (geneTotal y : ℝ) < D →
      cycleKernel rate N r x y ≤ η * cycleKernel rate N 0 x y) :
    ∑ y : State g N, cycleKernel rate N r x y.comp * S y.comp ≤ ε + c * w x + η * B := by
  have hK0 : ∀ y, 0 ≤ cycleKernel rate N r x y := cycleKernel_nonneg hrate hr x
  have hK00 : ∀ y, 0 ≤ cycleKernel rate N 0 x y := cycleKernel_nonneg hrate le_rfl x
  have hpt : ∀ y : State g N, cycleKernel rate N r x y.comp * S y.comp ≤
      ε * cycleKernel rate N r x y.comp + c * (cycleKernel rate N r x y.comp * w y.comp) +
        η * B * cycleKernel rate N 0 x y.comp := by
    intro y
    have h1 := hK0 y.comp
    have h3 : 0 ≤ η * B * cycleKernel rate N 0 x y.comp := mul_nonneg (mul_nonneg hη hB) (hK00 _)
    have h4 : 0 ≤ c * (cycleKernel rate N r x y.comp * w y.comp) :=
      mul_nonneg hc (mul_nonneg h1 (hw _))
    have h5 : 0 ≤ ε * cycleKernel rate N r x y.comp := mul_nonneg hε h1
    by_cases hK : cycleKernel rate N r x y.comp = 0
    · rw [hK, zero_mul]; linarith
    have hyN := cycleKernel_total hxN hK
    by_cases hD : D ≤ geneTotal y.comp
    · have := mul_le_mul_of_nonneg_left (hrich _ hyN hD) h1
      nlinarith
    · push Not at hD
      have hS := mul_le_mul_of_nonneg_left (hpoor _ hyN) h1
      have hd := mul_le_mul_of_nonneg_right (hdisc _ hD) hB
      nlinarith
  have hrow : ∑ y : State g N, cycleKernel rate N r x y.comp ≤ 1 :=
    cycleKernel_rowsum_le hrate hr x
  have hrow0 : ∑ y : State g N, cycleKernel rate N 0 x y.comp ≤ 1 :=
    cycleKernel_rowsum_le hrate le_rfl x
  have hw' : ∑ y : State g N, cycleKernel rate N r x y.comp * w y.comp ≤ w x := by
    have := sum_state_eq (g := g) (N := N) (fun z => cycleKernel rate N r x z * w z)
    rw [this]; exact hsup _
  calc ∑ y : State g N, cycleKernel rate N r x y.comp * S y.comp
      ≤ ∑ y : State g N, (ε * cycleKernel rate N r x y.comp +
          c * (cycleKernel rate N r x y.comp * w y.comp) +
          η * B * cycleKernel rate N 0 x y.comp) := sum_le_sum fun y _ => hpt y
    _ = ε * ∑ y : State g N, cycleKernel rate N r x y.comp +
          c * ∑ y : State g N, cycleKernel rate N r x y.comp * w y.comp +
          η * B * ∑ y : State g N, cycleKernel rate N 0 x y.comp := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]
    _ ≤ ε * 1 + c * w x + η * B * 1 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hrow hε)
          (mul_le_mul_of_nonneg_left hw' hc)) (mul_le_mul_of_nonneg_left hrow0 (mul_nonneg hη hB))
    _ = ε + c * w x + η * B := by ring

/-- Crude row estimate: every mother contributes at most `B`. -/
theorem row_bound_crude {rate : Comp g → Species g → ℝ} (hrate : ∀ x s, 0 ≤ rate x s) {N : ℕ}
    {r : ℝ} (hr : 0 ≤ r) {x : Comp g} (hxN : total x ≤ N) (S : Comp g → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hpoor : ∀ y : Comp g, total y = N → S y ≤ B) :
    ∑ y : State g N, cycleKernel rate N r x y.comp * S y.comp ≤ B := by
  have hpt : ∀ y : State g N, cycleKernel rate N r x y.comp * S y.comp ≤
      B * cycleKernel rate N r x y.comp := by
    intro y
    by_cases hK : cycleKernel rate N r x y.comp = 0
    · rw [hK]; simp
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hpoor _ (cycleKernel_total hxN hK))
      (cycleKernel_nonneg hrate hr _ _)
  calc _ ≤ ∑ y : State g N, B * cycleKernel rate N r x y.comp := sum_le_sum fun y _ => hpt y
    _ = B * ∑ y : State g N, cycleKernel rate N r x y.comp := by rw [mul_sum]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (cycleKernel_rowsum_le hrate hr x) hB
    _ = B := mul_one B

/-- Discount over `k ≥ t` reactions: `(1/(1+z))^k ≤ exp(-t z log 2)` for `z ∈ [0,1]`. -/
theorem discount_pow_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {k : ℕ} {t : ℝ} (hk : t ≤ k) :
    (1 / (1 + z)) ^ k ≤ Real.exp (-(t * z * Real.log 2)) := by
  have h1 : 1 / (1 + z) ≤ Real.exp (-(z * Real.log 2)) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (Real.exp_pos _)
    calc Real.exp (z * Real.log 2) ≤ Real.exp (Real.log (1 + z)) :=
          Real.exp_le_exp.mpr (mul_log_two_le_log_one_add hz0 hz1)
      _ = 1 + z := Real.exp_log (by linarith)
  have hzl : 0 ≤ z * Real.log 2 := mul_nonneg hz0 (Real.log_pos one_lt_two).le
  calc (1 / (1 + z)) ^ k ≤ Real.exp (-(z * Real.log 2)) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp (-(k * (z * Real.log 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(t * z * Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hk hzl
        linarith

end StochasticCorrectorProofs
