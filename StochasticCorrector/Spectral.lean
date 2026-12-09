module

public import StochasticCorrector.Defs

/-!
# Collatz–Wielandt upper bound for the spectral radius

If `A ≥ 0` entrywise and a strictly positive vector `v` satisfies `A v ≤ λ v`, then every complex
eigenvalue `μ` of `A` has `|μ| ≤ λ`, so `specRad A ≤ λ`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue of a real matrix has an eigenvector. -/
theorem exists_eigvec_of_mem_spectrum {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    ∃ z : n → ℂ, z ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ z = μ • z := by
  set B := A.map (algebraMap ℝ ℂ)
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨z, hz, hBz⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hμ
  refine ⟨z, hz, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hBz
  exact hBz.symm

/-- Collatz–Wielandt: an eigenvalue of a nonnegative matrix is bounded by any `λ` with
`A v ≤ λ v` for a strictly positive `v`. -/
theorem norm_eig_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ}
    (hv : ∀ i, 0 < v i) {c : ℝ} (hAv : ∀ i, ∑ j, A i j * v j ≤ c * v i) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖μ‖ ≤ c := by
  obtain ⟨z, hz, hBz⟩ := exists_eigvec_of_mem_spectrum hμ
  obtain ⟨i0, -⟩ := Function.ne_iff.mp hz
  have hne : (univ : Finset n).Nonempty := ⟨i0, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => ‖z j‖ / v j) hne
  set m := ‖z i‖ / v i with hm
  have hzle : ∀ j, ‖z j‖ ≤ m * v j := fun j => by
    have := hi j (mem_univ j)
    rwa [div_le_iff₀ (hv j)] at this
  have hmpos : 0 < m := by
    by_contra h
    replace h := not_lt.mp h
    apply hz
    funext j
    have := hzle j
    have h0 : ‖z j‖ ≤ 0 := this.trans (mul_nonpos_of_nonpos_of_nonneg h (hv j).le)
    simpa using h0
  have hzi : ‖z i‖ = m * v i := by rw [hm]; field_simp [(hv i).ne']
  have key : ‖μ‖ * ‖z i‖ ≤ c * ‖z i‖ := by
    have h1 : μ * z i = ∑ j, (A i j : ℂ) * z j := by
      have := congrFun hBz i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul] at this
      rw [← this]; rfl
    calc ‖μ‖ * ‖z i‖ = ‖μ * z i‖ := (norm_mul _ _).symm
      _ = ‖∑ j, (A i j : ℂ) * z j‖ := by rw [h1]
      _ ≤ ∑ j, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = ∑ j, A i j * ‖z j‖ := by
          refine sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]
      _ ≤ ∑ j, A i j * (m * v j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzle j) (hA i j)
      _ = m * ∑ j, A i j * v j := by rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ m * (c * v i) := mul_le_mul_of_nonneg_left (hAv i) hmpos.le
      _ = c * ‖z i‖ := by rw [hzi]; ring
  have hzipos : 0 < ‖z i‖ := by rw [hzi]; exact mul_pos hmpos (hv i)
  exact le_of_mul_le_mul_right key hzipos

/-- `specRad` is nonnegative. -/
theorem specRad_nonneg (A : Matrix n n ℝ) : 0 ≤ specRad A := ENNReal.toReal_nonneg

/-- Collatz–Wielandt upper bound for `specRad`. -/
theorem specRad_le_of_test {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ}
    (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 ≤ c) (hAv : ∀ i, ∑ j, A i j * v j ≤ c * v i) :
    specRad A ≤ c := by
  unfold specRad
  have h : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal c := by
    refine iSup₂_le fun μ hμ => ?_
    change ‖μ‖ₑ ≤ _
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · exact norm_eig_le hA hv hAv hμ
    · simpa using hc
  calc (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal ≤ (ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = c := ENNReal.toReal_ofReal hc

/-- Row-sum bound: a nonnegative matrix whose row sums are at most `c` has `specRad ≤ c`. -/
theorem specRad_le_of_rowsum {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i, ∑ j, A i j ≤ c) : specRad A ≤ c :=
  specRad_le_of_test hA (v := fun _ => 1) (fun _ => one_pos) hc
    (fun i => by simpa using hrow i)

end StochasticCorrectorProofs
