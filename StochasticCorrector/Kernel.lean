module

public import StochasticCorrector.Defs

/-!
# The discounted cycle kernel

Basic properties of `stepKernel`: nonnegativity, the support (every reaction adds one molecule,
so counts never decrease), substochastic row sums, a supermartingale principle, and the
discount comparison used for gene-poor cycles.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset

variable {g : ℕ}

theorem addOne_apply_self (x : Comp g) (s : Species g) : addOne x s s = x s + 1 := by
  simp [addOne]

theorem addOne_apply_ne (x : Comp g) {s t : Species g} (h : t ≠ s) : addOne x s t = x t := by
  simp [addOne, h]

theorem le_addOne (x : Comp g) (s t : Species g) : x t ≤ addOne x s t := by
  by_cases h : t = s
  · subst h; simp [addOne]
  · rw [addOne_apply_ne x h]

theorem total_addOne (x : Comp g) (s : Species g) : total (addOne x s) = total x + 1 := by
  unfold total addOne
  rw [← Finset.add_sum_erase _ _ (mem_univ s), ← Finset.add_sum_erase _ _ (mem_univ s)]
  simp only [Function.update_self]
  have : ∑ t ∈ univ.erase s, Function.update x s (x s + 1) t = ∑ t ∈ univ.erase s, x t :=
    sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)]
  rw [this]; ring

theorem geneTotal_addOne_some (x : Comp g) (i : Fin g) :
    geneTotal (addOne x (some i)) = geneTotal x + 1 := by
  unfold geneTotal addOne
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  have : ∑ j ∈ univ.erase i, Function.update x (some i) (x (some i) + 1) (some j)
      = ∑ j ∈ univ.erase i, x (some j) :=
    sum_congr rfl fun j hj => by
      rw [Function.update_of_ne]; exact fun h => ne_of_mem_erase hj (Option.some_injective _ h)
  rw [this]; ring

theorem geneTotal_addOne_none (x : Comp g) : geneTotal (addOne x none) = geneTotal x := by
  unfold geneTotal addOne
  refine sum_congr rfl fun i _ => ?_
  rw [Function.update_of_ne (Option.some_ne_none i)]

theorem geneTotal_le_addOne (x : Comp g) (s : Species g) : geneTotal x ≤ geneTotal (addOne x s) := by
  cases s with
  | none => rw [geneTotal_addOne_none]
  | some i => rw [geneTotal_addOne_some]; omega

variable (rate : Comp g → Species g → ℝ)

/-- Total reaction rate `Λ(x)`. -/
def totalRate (x : Comp g) : ℝ := ∑ s, rate x s

theorem stepKernel_zero (r : ℝ) (x y : Comp g) :
    stepKernel rate r 0 x y = if x = y then 1 else 0 := rfl

theorem stepKernel_succ (r : ℝ) (k : ℕ) (x y : Comp g) :
    stepKernel rate r (k + 1) x y =
      ∑ s, rate x s / (∑ s', rate x s' + r) * stepKernel rate r k (addOne x s) y := rfl

variable {rate}

theorem stepKernel_nonneg (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) :
    ∀ k x y, 0 ≤ stepKernel rate r k x y := by
  intro k
  induction k with
  | zero => intro x y; rw [stepKernel_zero]; split_ifs <;> norm_num
  | succ k ih =>
    intro x y
    rw [stepKernel_succ]
    refine sum_nonneg fun s _ => mul_nonneg ?_ (ih _ _)
    exact div_nonneg (hrate x s) (add_nonneg (sum_nonneg fun s' _ => hrate x s') hr)

/-- Support of the kernel: `k` reactions add exactly `k` molecules and never remove any. -/
theorem stepKernel_support {r : ℝ} :
    ∀ k x y, stepKernel rate r k x y ≠ 0 →
      total y = total x + k ∧ (∀ s, x s ≤ y s) ∧ geneTotal x ≤ geneTotal y := by
  intro k
  induction k with
  | zero =>
    intro x y h
    rw [stepKernel_zero] at h
    split_ifs at h with hxy
    · subst hxy; exact ⟨rfl, fun _ => le_rfl, le_rfl⟩
    · exact absurd rfl h
  | succ k ih =>
    intro x y h
    rw [stepKernel_succ] at h
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero h
    have hk : stepKernel rate r k (addOne x s) y ≠ 0 := right_ne_zero_of_mul hs
    obtain ⟨h1, h2, h3⟩ := ih _ _ hk
    refine ⟨by rw [h1, total_addOne]; ring, fun t => (le_addOne x s t).trans (h2 t),
      (geneTotal_le_addOne x s).trans h3⟩

/-- One reaction step of a nonnegative function: if `∑ₛ rate(x,s) h(x+s) ≤ Λ(x) h(x)` for every `x`,
the discounted expectation of `h` after any number of reactions is at most `h` at the start. -/
theorem stepKernel_supermart (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r)
    {h : Comp g → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hstep : ∀ x, ∑ s, rate x s * h (addOne x s) ≤ totalRate rate x * h x) :
    ∀ k x (S : Finset (Comp g)), ∑ y ∈ S, stepKernel rate r k x y * h y ≤ h x := by
  intro k
  induction k with
  | zero =>
    intro x S
    simp only [stepKernel_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hh x
  | succ k ih =>
    intro x S
    have hΛ : 0 ≤ totalRate rate x := sum_nonneg fun s _ => hrate x s
    simp only [stepKernel_succ, sum_mul]
    rw [sum_comm]
    have e : ∀ s, ∑ y ∈ S, rate x s / (∑ s', rate x s' + r) * stepKernel rate r k (addOne x s) y
        * h y = rate x s / (totalRate rate x + r) *
          ∑ y ∈ S, stepKernel rate r k (addOne x s) y * h y := by
      intro s; rw [mul_sum]; refine sum_congr rfl fun y _ => ?_; unfold totalRate; ring
    simp only [e]
    rcases (add_nonneg hΛ hr).eq_or_lt with h0 | hpos
    · simp [← h0]
      exact hh x
    · calc ∑ s, rate x s / (totalRate rate x + r) *
            ∑ y ∈ S, stepKernel rate r k (addOne x s) y * h y
          ≤ ∑ s, rate x s / (totalRate rate x + r) * h (addOne x s) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _ _)
              (div_nonneg (hrate x s) hpos.le)
        _ = (∑ s, rate x s * h (addOne x s)) / (totalRate rate x + r) := by
            rw [sum_div]; refine sum_congr rfl fun s _ => by ring
        _ ≤ (totalRate rate x * h x) / (totalRate rate x + r) :=
            div_le_div_of_nonneg_right (hstep x) hpos.le
        _ ≤ h x := by
            rw [div_le_iff₀ hpos]; nlinarith [hh x]

/-- Row sums of the kernel are at most one. -/
theorem stepKernel_rowsum_le (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) (k : ℕ)
    (x : Comp g) (S : Finset (Comp g)) : ∑ y ∈ S, stepKernel rate r k x y ≤ 1 := by
  have := stepKernel_supermart hrate hr (h := fun _ => 1) (fun _ => zero_le_one)
    (fun x => by simp [totalRate]) k x S
  simpa using this

/-- Discount comparison: if every composition with fewer than `D` genes reacts at total rate at
most `Λ`, then for a target `y` with fewer than `D` genes each of the `k` reactions is discounted by
at least `Λ / (Λ + r)`. -/
theorem stepKernel_discount (hrate : ∀ x s, 0 ≤ rate x s) {r : ℝ} (hr : 0 ≤ r) {D Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ x, (geneTotal x : ℝ) < D → totalRate rate x ≤ Λ)
    {y : Comp g} (hy : (geneTotal y : ℝ) < D) :
    ∀ k x, stepKernel rate r k x y ≤ (Λ / (Λ + r)) ^ k * stepKernel rate 0 k x y := by
  intro k
  induction k with
  | zero => intro x; simp [stepKernel]
  | succ k ih =>
    intro x
    simp only [stepKernel_succ, add_zero, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hc0 : 0 ≤ Λ / (Λ + r) := div_nonneg hΛ.le (by linarith)
    have hK0 := stepKernel_nonneg hrate le_rfl k (addOne x s) y
    by_cases hz : stepKernel rate r k (addOne x s) y = 0
    · rw [hz, mul_zero]
      exact mul_nonneg (pow_nonneg hc0 _) (mul_nonneg
        (div_nonneg (hrate x s) (sum_nonneg fun s' _ => hrate x s')) hK0)
    · have hsupp := (stepKernel_support k (addOne x s) y hz).2.2
      have hgx : (geneTotal x : ℝ) < D :=
        lt_of_le_of_lt (by exact_mod_cast (geneTotal_le_addOne x s).trans hsupp) hy
      have hΛx : totalRate rate x ≤ Λ := hbound x hgx
      have hΛx0 : 0 ≤ totalRate rate x := sum_nonneg fun s' _ => hrate x s'
      have hstep : rate x s / (∑ s', rate x s' + r) ≤
          Λ / (Λ + r) * (rate x s / ∑ s', rate x s') := by
        change rate x s / (totalRate rate x + r) ≤ Λ / (Λ + r) * (rate x s / totalRate rate x)
        rcases hΛx0.eq_or_lt with h0 | hpos
        · have : rate x s = 0 := by
            have hle : rate x s ≤ totalRate rate x :=
              single_le_sum (fun s' _ => hrate x s') (mem_univ s)
            linarith [hrate x s]
          simp [this]
        · rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
          have := hrate x s
          nlinarith [mul_le_mul_of_nonneg_left hΛx this, mul_nonneg this hr]
      calc rate x s / (∑ s', rate x s' + r) * stepKernel rate r k (addOne x s) y
          ≤ (Λ / (Λ + r) * (rate x s / ∑ s', rate x s')) *
              ((Λ / (Λ + r)) ^ k * stepKernel rate 0 k (addOne x s) y) :=
            mul_le_mul hstep (ih _) (stepKernel_nonneg hrate hr k _ y)
              (mul_nonneg hc0 (div_nonneg (hrate x s) (sum_nonneg fun s' _ => hrate x s')))
        _ = (Λ / (Λ + r)) ^ (k + 1) *
              (rate x s / (∑ s', rate x s') * stepKernel rate 0 k (addOne x s) y) := by ring

end StochasticCorrectorProofs
