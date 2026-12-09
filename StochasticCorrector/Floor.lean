module

public import StochasticCorrector.Spectral
public import StochasticCorrector.Kernel
public import StochasticCorrector.Split

/-!
# The universal assortment floor (Theorem 1)

For every chemistry, a daughter of a mother holding at most `2gM` gene copies is viable with
probability at most `(1 - 2^{-2M})^g`; hence every row sum of the renewal operator is at most
`2 (1 - 2^{-2M})^g`, which is below one when `4^M ≤ g`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

/-! ### AM–GM consequences -/

theorem amgm {g : ℕ} (hg : 0 < g) (z : Fin g → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ^ ((1 : ℝ) / g) ≤ (∑ i, z i) / g := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hw : ∑ _i : Fin g, (1 : ℝ) / g = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 : ℝ) / g) z
    (fun i _ => by positivity) hw (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i)] at h
  calc (∏ i, z i) ^ ((1 : ℝ) / g) ≤ ∑ i, (1 : ℝ) / g * z i := h
    _ = (∑ i, z i) / g := by rw [← Finset.mul_sum]; ring

theorem rpow_inv_pow {g : ℕ} (hg : 0 < g) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / g)) ^ g = x := by
  have hgpos : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have : (1 : ℝ) / g * g = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem prod_one_sub_le {g : ℕ} (hg : 0 < g) (t : Fin g → ℝ) (h0 : ∀ i, 0 ≤ t i)
    (h1 : ∀ i, t i ≤ 1) :
    ∏ i, (1 - t i) ≤ (1 - (∏ i, t i) ^ ((1 : ℝ) / g)) ^ g := by
  have hs0 : ∀ i, 0 ≤ 1 - t i := fun i => by linarith [h1 i]
  have hP0 : 0 ≤ ∏ i, (1 - t i) := Finset.prod_nonneg fun i _ => hs0 i
  have hA : (∏ i, (1 - t i)) ^ ((1 : ℝ) / g) ≤ (∑ i, (1 - t i)) / g := amgm hg _ hs0
  have hB : (∏ i, t i) ^ ((1 : ℝ) / g) ≤ (∑ i, t i) / g := amgm hg _ h0
  have hsum : (∑ i, (1 - t i)) / g + (∑ i, t i) / g = 1 := by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp only [sub_add_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    field_simp
  have hA0 : 0 ≤ (∏ i, (1 - t i)) ^ ((1 : ℝ) / g) := Real.rpow_nonneg hP0 _
  have hAB : (∏ i, (1 - t i)) ^ ((1 : ℝ) / g) ≤ 1 - (∏ i, t i) ^ ((1 : ℝ) / g) := by linarith
  calc ∏ i, (1 - t i) = ((∏ i, (1 - t i)) ^ ((1 : ℝ) / g)) ^ g := (rpow_inv_pow hg hP0).symm
    _ ≤ (1 - (∏ i, t i) ^ ((1 : ℝ) / g)) ^ g := pow_le_pow_left₀ hA0 hAB g

/-- The viability probability of a daughter is maximal at equal shares. -/
theorem viable_prob_le {g M : ℕ} (hg : 0 < g) (m : Fin g → ℕ) (hm : ∑ i, m i ≤ 2 * g * M) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ m i) ≤ (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  refine (prod_one_sub_le hg (fun i => (1 / 2 : ℝ) ^ m i) (fun i => by positivity)
    (fun i => pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
  have hprod : ∏ i, (1 / 2 : ℝ) ^ m i = (1 / 2 : ℝ) ^ (∑ i, m i) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod]
  have hmono : (1 / 2 : ℝ) ^ (2 * g * M) ≤ (1 / 2 : ℝ) ^ (∑ i, m i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hval : ((1 / 2 : ℝ) ^ (2 * g * M)) ^ ((1 : ℝ) / g) = (1 / 2 : ℝ) ^ (2 * M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : ((2 * g * M : ℕ) : ℝ) * (1 / g) = ((2 * M : ℕ) : ℝ) := by
      have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have hlow : (1 / 2 : ℝ) ^ (2 * M) ≤ ((1 / 2 : ℝ) ^ (∑ i, m i)) ^ ((1 : ℝ) / g) := by
    rw [← hval]; exact Real.rpow_le_rpow (by positivity) hmono (by positivity)
  have h0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (∑ i, m i)) ^ ((1 : ℝ) / g) :=
    Real.rpow_nonneg (by positivity) _
  have h1 : ((1 / 2 : ℝ) ^ (∑ i, m i)) ^ ((1 : ℝ) / g) ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) g

theorem floor_lt_one {g M : ℕ} (h : 4 ^ M ≤ g) : 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g < 1 := by
  set x : ℝ := (1 / 2 : ℝ) ^ (2 * M) with hxdef
  have hxle : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx4 : x * (4 : ℝ) ^ M = 1 := by
    rw [hxdef, pow_mul, ← mul_pow]; norm_num
  have hg4 : (4 : ℝ) ^ M ≤ g := by exact_mod_cast h
  have hx0 : 0 ≤ x := by positivity
  have hgx : 1 ≤ (g : ℝ) * x := by nlinarith
  have h1 : (1 - x) ^ g ≤ Real.exp (-x) ^ g :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) g
  have h2 : Real.exp (-x) ^ g = Real.exp (-((g : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-((g : ℝ) * x)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    have hpos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
    calc 2 * (Real.exp 1)⁻¹ < Real.exp 1 * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_right he hpos
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
  nlinarith [h1, h2, h3, h4]

/-! ### From compositions to states -/

theorem State.comp_injective {g N : ℕ} : Function.Injective (State.comp : State g N → Comp g) := by
  intro x y h
  funext s
  exact Fin.ext (congrFun h s)

theorem State.comp_le {g N : ℕ} (x : State g N) (s : Species g) : x.comp s ≤ N :=
  Nat.lt_succ_iff.mp (x s).isLt

/-- A sum over states is a sum over the image of `State.comp`. -/
theorem sum_state_eq {g N : ℕ} (F : Comp g → ℝ) :
    ∑ x : State g N, F x.comp = ∑ z ∈ (univ : Finset (State g N)).image State.comp, F z := by
  rw [sum_image fun x _ y _ h => State.comp_injective h]

/-- Sums over daughter states of a state `y` reduce to the box below `y`. -/
theorem sum_state_split {g N : ℕ} (y : State g N) (F : Comp g → ℝ) :
    ∑ x : State g N, splitProb y.comp x.comp * F x.comp =
      ∑ z ∈ box y.comp, splitProb y.comp z * F z := by
  rw [sum_state_eq (fun z => splitProb y.comp z * F z)]
  symm
  refine sum_subset (fun z hz => ?_) (fun z _ hz => by rw [splitProb_eq_zero_of_not_mem hz, zero_mul])
  simp only [box, Fintype.mem_piFinset, mem_range] at hz
  simp only [mem_image, mem_univ, true_and]
  refine ⟨fun s => ⟨z s, by have := hz s; have := State.comp_le y s; omega⟩, ?_⟩
  funext s; rfl

theorem cycleKernel_nonneg {g : ℕ} {rate : Comp g → Species g → ℝ} (hrate : ∀ x s, 0 ≤ rate x s)
    {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (x y : Comp g) : 0 ≤ cycleKernel rate N r x y :=
  stepKernel_nonneg hrate hr _ x y

theorem renewal_nonneg {g : ℕ} {rate : Comp g → Species g → ℝ} (hrate : ∀ x s, 0 ≤ rate x s)
    {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (x x' : State g N) : 0 ≤ renewal rate N r x x' := by
  unfold renewal
  simp only [Matrix.of_apply]
  split_ifs
  · exact mul_nonneg zero_le_two (sum_nonneg fun y _ =>
      mul_nonneg (cycleKernel_nonneg hrate hr _ _) (splitProb_nonneg _ _))
  · exact le_rfl

/-- The cycle kernel is supported on mothers holding exactly `N` molecules. -/
theorem cycleKernel_total {g : ℕ} {rate : Comp g → Species g → ℝ} {N : ℕ} {r : ℝ} {x y : Comp g}
    (hx : total x ≤ N) (h : cycleKernel rate N r x y ≠ 0) : total y = N := by
  have := (stepKernel_support _ x y h).1
  omega

/-- Row sums of the discounted cycle kernel over states are at most one. -/
theorem cycleKernel_rowsum_le {g : ℕ} {rate : Comp g → Species g → ℝ} (hrate : ∀ x s, 0 ≤ rate x s)
    {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Comp g) :
    ∑ y : State g N, cycleKernel rate N r x y.comp ≤ 1 := by
  rw [sum_state_eq (fun z => cycleKernel rate N r x z)]
  exact stepKernel_rowsum_le hrate hr _ x _

/-- Row sums of the renewal operator, written through the daughter distribution. -/
theorem renewal_rowsum {g N : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (x : State g N)
    (v : State g N → ℝ) :
    ∑ x', renewal rate N r x x' * v x' =
      if total x.comp ≤ N ∧ Viable x.comp then
        2 * ∑ y : State g N, cycleKernel rate N r x.comp y.comp *
          ∑ x' : State g N, splitProb y.comp x'.comp * (if Viable x'.comp then v x' else 0)
      else 0 := by
  unfold renewal
  simp only [Matrix.of_apply]
  split_ifs with h
  · rw [mul_sum]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs with h1 h2 h2
    · simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun y _ => by ring
    all_goals first
      | (exfalso; tauto)
      | simp
  · refine sum_eq_zero fun x' _ => ?_
    rw [ite_eq_right (by tauto), zero_mul]

/-- **Universal floor, row form.** For every nonnegative chemistry and every `r ≥ 0`, each row sum
of the renewal operator for division at `N = 2gM` is at most `2 (1 - 2^{-2M})^g`. -/
theorem renewal_rowsum_le {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (x : State g (2 * g * M)) :
    ∑ x', renewal rate (2 * g * M) r x x' ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
  have hc0 : 0 ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g :=
    mul_nonneg zero_le_two (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)
  have h := renewal_rowsum rate r x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  split_ifs with hx
  · have hinner : ∀ y : State g (2 * g * M), cycleKernel rate (2 * g * M) r x.comp y.comp *
        ∑ x' : State g (2 * g * M), splitProb y.comp x'.comp * (if Viable x'.comp then 1 else 0) ≤
        cycleKernel rate (2 * g * M) r x.comp y.comp * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by
      intro y
      by_cases hz : cycleKernel rate (2 * g * M) r x.comp y.comp = 0
      · simp [hz]
      · refine mul_le_mul_of_nonneg_left ?_ (cycleKernel_nonneg hrate hr _ _)
        rw [sum_state_split y (fun z => if Viable z then 1 else 0), sum_splitProb_viable]
        have htot := cycleKernel_total hx.1 hz
        refine viable_prob_le hg (fun i => y.comp (some i)) ?_
        have : ∑ i, y.comp (some i) ≤ total y.comp := by
          unfold total; rw [Fintype.sum_option]; omega
        omega
    calc 2 * ∑ y : State g (2 * g * M), cycleKernel rate (2 * g * M) r x.comp y.comp *
          ∑ x' : State g (2 * g * M), splitProb y.comp x'.comp * (if Viable x'.comp then 1 else 0)
        ≤ 2 * ∑ y : State g (2 * g * M), cycleKernel rate (2 * g * M) r x.comp y.comp *
            (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hinner y) zero_le_two
      _ = 2 * ((∑ y : State g (2 * g * M), cycleKernel rate (2 * g * M) r x.comp y.comp) *
            (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g) := by rw [sum_mul]
      _ ≤ 2 * (1 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (cycleKernel_rowsum_le hrate hr _) ?_) zero_le_two
          exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _
      _ = 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g := by ring
  · exact hc0

/-- **Theorem 1 (universal assortment floor).** For every nonnegative chemistry and every `r ≥ 0`,
`specRad T(r) ≤ 2 (1 - 2^{-2M})^g`, and this is `< 1` when `4^M ≤ g`. -/
theorem floor_specRad_lt_one {g M : ℕ} (hg : 0 < g) {rate : Comp g → Species g → ℝ}
    (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (h4 : 4 ^ M ≤ g) :
    specRad (renewal rate (2 * g * M) r) < 1 := by
  have hc0 : 0 ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * M)) ^ g :=
    mul_nonneg zero_le_two (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)
  exact lt_of_le_of_lt (specRad_le_of_rowsum (renewal_nonneg hrate hr) hc0
    (renewal_rowsum_le hg hrate hr)) (floor_lt_one h4)

end StochasticCorrectorProofs
