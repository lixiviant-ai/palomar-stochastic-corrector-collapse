module

public import StochasticCorrector.Floor

/-!
# Cooperation laws

The geometric, harmonic and minimum cooperation laws are admissible: `Φ ≥ 0` and `Φ n ≤ G/g`. This is
the only property of the cooperation law that the collapse theorem uses.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

variable {g : ℕ}

/-- If `Φ n = m` whenever `n > 0` and `Φ = 0` when `n = 0`, then `Φ n ≤ G/g` follows from `m ≤ G/g`. -/
theorem mul_total_of_div {m : ℝ} (x : Comp g) (hm : m ≤ (geneTotal x : ℝ) / g) (hg : 0 ≤ (geneTotal x : ℝ) / g) :
    m / (total x : ℝ) * (total x : ℝ) ≤ (geneTotal x : ℝ) / g := by
  rcases eq_or_ne (total x : ℝ) 0 with h | h
  · rw [h, mul_zero]; exact hg
  · rw [div_mul_cancel₀ _ h]; exact hm

theorem geometricCoop_admissible (hg : 0 < g) : CoopAdmissible (geometricCoop (g := g)) := by
  intro x
  have hz : ∀ i, (0 : ℝ) ≤ x (some i) := fun i => by positivity
  refine ⟨by unfold geometricCoop; positivity, ?_⟩
  unfold geometricCoop
  refine mul_total_of_div x ?_ (by positivity)
  have := amgm hg (fun i => (x (some i) : ℝ)) hz
  simpa [geneTotal] using this

theorem harmonicCoop_admissible (hg : 0 < g) : CoopAdmissible (harmonicCoop (g := g)) := by
  intro x
  unfold harmonicCoop
  split_ifs with hv
  swap
  · simp only [zero_mul, le_refl, true_and]; positivity
  have hpos : ∀ i, (0 : ℝ) < x (some i) := fun i => by exact_mod_cast hv i
  have hsum : 0 < ∑ i, 1 / (x (some i) : ℝ) :=
    sum_pos (fun i _ => by have := hpos i; positivity) ⟨⟨0, hg⟩, mem_univ _⟩
  refine ⟨by positivity, mul_total_of_div x ?_ (by positivity)⟩
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hm := Real.harm_mean_le_geom_mean univ ⟨⟨0, hg⟩, mem_univ _⟩ (fun _ => (1 : ℝ))
    (fun i => (x (some i) : ℝ)) (fun _ _ => one_pos) (by simp [hg]) (fun i _ => hpos i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Real.rpow_one] at hm
  have ham := amgm hg (fun i => (x (some i) : ℝ)) (fun i => (hpos i).le)
  rw [one_div] at ham
  simpa [geneTotal] using hm.trans ham

theorem minimumCoop_admissible (hg : 0 < g) : CoopAdmissible (minimumCoop (g := g)) := by
  intro x
  have hinf0 : 0 ≤ ⨅ i, (x (some i) : ℝ) := Real.iInf_nonneg fun i => by positivity
  refine ⟨by unfold minimumCoop; positivity, ?_⟩
  unfold minimumCoop
  refine mul_total_of_div x ?_ (by positivity)
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  rw [le_div_iff₀ hgr]
  have hle : ∀ i, (⨅ j, (x (some j) : ℝ)) ≤ x (some i) := fun i =>
    ciInf_le ⟨0, fun _ ⟨j, hj⟩ => hj ▸ by positivity⟩ i
  calc (⨅ i, (x (some i) : ℝ)) * g = ∑ _i : Fin g, ⨅ j, (x (some j) : ℝ) := by
        simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i, (x (some i) : ℝ) := sum_le_sum fun i _ => hle i
    _ = geneTotal x := by simp [geneTotal]

end StochasticCorrectorProofs
