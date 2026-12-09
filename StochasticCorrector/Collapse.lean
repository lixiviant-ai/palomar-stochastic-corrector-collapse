module

public import StochasticCorrector.CollapseRows

/-!
# Theorem 3: quantitative large-`M` collapse

For the stochastic-corrector kinetics below the protocell Eigen threshold (`q σ < 1`), every
admissible cooperation law and division at `N = 2gM` molecules with `N ≥ 726 β³ log N`, the renewal
operator has spectral radius below one as soon as the washout rate `r` satisfies
`g r ≥ 324 β³ log N / (σ₋ N)`.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Finset Real

set_option linter.unusedSimpArgs false

variable {g : ℕ}

theorem renewal_zero_size (hg : 0 < g) (rate : Comp g → Species g → ℝ) (r : ℝ)
    (x x' : State g 0) : renewal rate 0 r x x' = 0 := by
  simp only [renewal, Matrix.of_apply]
  rw [ite_eq_right]
  rintro ⟨-, hv, -⟩
  have h1 := hv ⟨0, hg⟩
  have h2 : x.comp (some ⟨0, hg⟩) ≤ 0 := State.comp_le x _
  omega

theorem qEff_nonneg {q σ : ℝ} (hq : 0 ≤ q) : 0 ≤ qEff q σ := le_trans hq (le_max_left _ _)

theorem qEff_lt_one {q σ : ℝ} (hq1 : q < 1) (hqσ : q * σ < 1) : qEff q σ < 1 :=
  max_lt hq1 hqσ

/-- `β = ⌈2/(1-q̃)⌉` satisfies `β ≥ 3` and `(1 - q̃) β ≥ 2`. -/
theorem betaExp_spec {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqσ : q * σ < 1) :
    3 ≤ betaExp q σ ∧ 2 ≤ (1 - qEff q σ) * betaExp q σ := by
  have hqe0 : 0 < qEff q σ := lt_of_lt_of_le hq0 (le_max_left _ _)
  have hqe1 := qEff_lt_one hq1 hqσ
  have hpos : 0 < 1 - qEff q σ := by linarith
  have hceil : 2 / (1 - qEff q σ) ≤ betaExp q σ := Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · have h2 : 2 < 2 / (1 - qEff q σ) := by
      rw [lt_div_iff₀ hpos]; nlinarith
    have : (2 : ℝ) < betaExp q σ := lt_of_lt_of_le h2 hceil
    exact_mod_cast (show (2 : ℕ) < betaExp q σ by exact_mod_cast this)
  · rw [div_le_iff₀ hpos] at hceil; linarith

-- The proof assembles every bound of the collapse argument in one context.
set_option maxHeartbeats 1000000 in
/-- **Theorem 3 (quantitative collapse).** -/
theorem collapse_specRad_lt_one (hg : 0 < g) {θ q σ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1) {coop : Comp g → ℝ}
    (hcoop : CoopAdmissible coop) (M : ℕ)
    (hM : 726 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) ≤ 2 * g * M) {r : ℝ}
    (hr : 324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) / (min σ 1 * (2 * g * M)) ≤
      g * r) :
    specRad (renewal (scmRate θ q σ coop) (2 * g * M) r) < 1 := by
  -- the degenerate size `M = 0`: no viable newborns
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [Nat.mul_zero]
    have := specRad_le_of_rowsum (A := renewal (scmRate θ q σ coop) 0 r) (c := 0)
      (fun i j => by rw [renewal_zero_size hg]) le_rfl
      (fun i => by simp [renewal_zero_size hg])
    linarith
  -- notation
  obtain ⟨hβ3, hβα⟩ := betaExp_spec hq0 hq1 hqσ
  obtain ⟨β, hβdef⟩ : ∃ β, β = betaExp q σ := ⟨_, rfl⟩
  rw [← hβdef] at hM hr hβ3 hβα
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * g * M := ⟨_, rfl⟩
  rw [← hNdef]
  have hNr : (N : ℝ) = 2 * g * M := by rw [hNdef]; push_cast; ring
  rw [← hNr] at hM hr
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hN2 : (2 : ℝ) ≤ N := by rw [hNr]; nlinarith
  have hnum : CollapseNum β (N : ℝ) := ⟨hβ3, hN2, hM⟩
  have hNpos := hnum.N_pos
  have hl := hnum.logN_pos
  have hl1 := hnum.logN_ge_one
  have hNbig := hnum.N_ge_big
  have hb := hnum.beta_ge
  set ℓ := Real.log N with hℓ
  set σm := min σ 1 with hσm
  have hσm : 0 < σm := lt_min hσ one_pos
  set qe := qEff q σ with hqe
  have hqe0 : 0 ≤ qe := qEff_nonneg hq0.le
  set α : ℝ := qe * β with hαdef
  have hα0 : 0 ≤ α := mul_nonneg hqe0 (by positivity)
  have hαβ2 : α ≤ (β : ℝ) - 2 := by rw [hαdef]; linarith
  have hαβ : α ≤ β := by linarith
  have hβ1 : 1 ≤ β := by omega
  -- the washout rate is positive
  have hgrpos : 0 < (g : ℝ) * r := lt_of_lt_of_le (by positivity) hr
  have hrpos : 0 < r := by
    by_contra h; push Not at h; nlinarith
  -- kinetics
  set rate := scmRate θ q σ coop with hrate_def
  have hcoopnn : ∀ x, 0 ≤ coop x := fun x => (hcoop x).1
  have hrate : ∀ x s, 0 ≤ rate x s := scmRate_nonneg hq0.le hq1.le hσ hcoopnn
  -- parameters of the test vector
  set J : ℕ := 2 * β + 2 with hJ
  set L : ℝ := (N : ℝ) ^ J with hL
  have hLpos : 0 < L := by positivity
  set s : ℝ := Real.sqrt (8 * ((β : ℝ) + 4) * ℓ / N) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 * N = 8 * ((β : ℝ) + 4) * ℓ := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  set a : ℝ := N * (1 / 2 - s / 4) with ha
  obtain ⟨ha1, haN, hratio⟩ := hnum.cut_bounds hs0 hs2 ha
  have ha0 : 0 ≤ a := by linarith
  set z : ℝ := 4 * (2 * (β : ℝ) + 2) * ℓ / (N * Real.log 2) with hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hzpos : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; exact hnum.z_cond
  set Λ : ℝ := r / z with hΛ
  have hΛpos : 0 < Λ := div_pos hrpos hzpos
  set D : ℝ := g * σm * Λ with hD
  -- the gene-rich threshold
  have hD21 : 21 * (β : ℝ) ^ 2 ≤ D := by
    have hX : 324 * (β : ℝ) ^ 3 * ℓ ≤ g * r * σm * N := by
      have := (div_le_iff₀ (by positivity : 0 < σm * N)).mp hr
      linarith
    have e : D = g * r * σm * N * Real.log 2 / (4 * (2 * (β : ℝ) + 2) * ℓ) := by
      rw [hD, hΛ, hz]; field_simp
    rw [e]; exact hnum.rich_threshold hX
  -- weights
  set wmax : ℝ := rising N β / qprod α N with hwmax
  set wmin : ℝ := (β.factorial : ℝ) / qprod α N with hwmin
  have hQN := qprod_pos hα0 N
  have hwmin0 : 0 < wmin := div_pos (by exact_mod_cast β.factorial_pos) hQN
  have hwmax0 : 0 ≤ wmax := div_nonneg (rising_nonneg (by positivity) β) hQN.le
  have hwmaxmin : wmax ≤ 2 * (N : ℝ) ^ β * wmin := by
    have h1 : rising N β ≤ 2 * (N : ℝ) ^ β :=
      (rising_le_pow (by positivity) β).trans hnum.add_pow_le
    have h2 : (1 : ℝ) ≤ β.factorial := by exact_mod_cast β.factorial_pos
    rw [hwmax, hwmin, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hQN.le
    nlinarith [pow_pos hNpos β]
  -- exponential smallness
  set E : ℝ := Real.exp (-(((β : ℝ) + 4) * ℓ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsmall : Real.exp (s * (a - N / 2) + N * s ^ 2 / 8) = E := by
    rw [hE]; congr 1; rw [ha]; linear_combination (-1 / 8 : ℝ) * hs2
  have hLtail : L * Real.exp (-(N : ℝ) / 8) ≤ E := by
    rw [hL, hnum.pow_eq_exp, ← Real.exp_add, hE]
    apply Real.exp_le_exp.mpr
    have := hnum.tail_cond
    rw [hJ]; push_cast; linarith
  have hNE : (N : ℝ) ^ β * E ≤ 1 / 19602 := by
    rw [hnum.pow_eq_exp, hE, ← Real.exp_add]
    have : Real.exp ((β : ℝ) * ℓ + -(((β : ℝ) + 4) * ℓ)) ≤ Real.exp (-ℓ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine this.trans ?_
    rw [Real.exp_neg, hℓ, Real.exp_log hNpos]
    exact inv_anti₀ (by norm_num) hNbig |>.trans_eq (by norm_num)
  -- the ratio of denominators at the small-daughter cut
  have hm2 : 2 ≤ ⌊a⌋₊ + 1 := by
    have : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
    omega
  have hmN : ⌊a⌋₊ + 1 ≤ N := by
    have : ⌊a⌋₊ < N := (Nat.floor_lt ha0).mpr haN
    omega
  set ρm : ℝ := qprod α N / qprod α (⌊a⌋₊ + 1) with hρm
  have hρm0 : 0 ≤ ρm := div_nonneg hQN.le (qprod_pos hα0 _).le
  have hρm : ρm ≤ (2 : ℝ) ^ α * Real.exp 0.1 := by
    refine (qprod_ratio_le hα0 hm2 hmN).trans ?_
    have e : (((⌊a⌋₊ + 1 : ℕ) : ℝ) - 1) = ⌊a⌋₊ := by push_cast; ring
    rw [e]
    have hfl : (0 : ℝ) < ⌊a⌋₊ := by
      have h1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
      exact_mod_cast Nat.lt_of_lt_of_le one_pos h1
    calc (((N : ℝ) - 1) / ⌊a⌋₊) ^ α ≤ (2 * Real.exp (0.1 / β)) ^ α :=
          Real.rpow_le_rpow (div_nonneg (by linarith) hfl.le) hratio hα0
      _ = (2 : ℝ) ^ α * Real.exp (0.1 / β * α) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      _ ≤ (2 : ℝ) ^ α * Real.exp 0.1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  set c : ℝ := (1 / 2) ^ β * Real.exp 0.1 * ρm with hc
  have hc0 : 0 ≤ c := by positivity
  have hc31 : c ≤ 0.31 := by
    refine le_trans ?_ (CollapseNum.main_factor (β := β) hαβ2)
    rw [hc]
    exact mul_le_mul_of_nonneg_left hρm (by positivity)
  -- the discount on gene-poor mothers
  set η : ℝ := Real.exp (-((J : ℝ) * ℓ)) with hη
  have hη0 : 0 ≤ η := (Real.exp_pos _).le
  have hηE : η ≤ E := by
    apply Real.exp_le_exp.mpr
    rw [hJ]; push_cast; nlinarith
  have hbound : ∀ x : Comp g, (geneTotal x : ℝ) < D → totalRate rate x ≤ Λ := by
    intro x hx
    refine (totalRate_scm_le hg hθ0 hθ1 hσ hcoop x).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (geneTotal x : ℝ) ≤ D := hx.le
    rw [hD] at this; linarith
  have hΛr : Λ / (Λ + r) = 1 / (1 + z) := by
    rw [hΛ]; field_simp
  -- the bounds on one daughter
  set B : ℝ := wmax + L * wmax * Real.exp (-(N : ℝ) / 8) with hB
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ≤ 2 * wmax := by
    have : L * wmax * Real.exp (-(N : ℝ) / 8) ≤ wmax := by
      calc L * wmax * Real.exp (-(N : ℝ) / 8) = wmax * (L * Real.exp (-(N : ℝ) / 8)) := by ring
        _ ≤ wmax * 1 := mul_le_mul_of_nonneg_left (hLtail.trans hE1) hwmax0
        _ = wmax := mul_one _
    rw [hB]; linarith
  have hpoor : ∀ y : Comp g, total y = N → dsum α β N L y ≤ B := fun y hy =>
    (dsum_le_poor hα0 hαβ hLpos.le hy).trans_eq (by rw [hB])
  set ε : ℝ := wmax * E + L * wmax * Real.exp (-(N : ℝ) / 8) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hrich : ∀ y : Comp g, total y = N → D ≤ geneTotal y →
      dsum α β N L y ≤ ε + c * wfun α β y := by
    intro y hy hDy
    have hG : 21 * (β : ℝ) ^ 2 ≤ geneTotal y := hD21.trans hDy
    have hβG : β ≤ geneTotal y := by
      have hsq : (β : ℝ) ≤ (β : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (n := 2) (by norm_num) β
      have : (β : ℝ) ≤ geneTotal y := by linarith [sq_nonneg (β : ℝ)]
      exact_mod_cast this
    have hlah : 2 * (β : ℝ) ^ 2 / ((geneTotal y : ℝ) - β + 1) ≤ 0.1 := by
      have hsq : (β : ℝ) ≤ (β : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (n := 2) (by norm_num) β
      have hpos : (0 : ℝ) < (geneTotal y : ℝ) - β + 1 := by linarith [sq_nonneg (β : ℝ)]
      have h := sq_nonneg ((β : ℝ) - 1 / 2)
      have e : ((β : ℝ) - 1 / 2) ^ 2 = (β : ℝ) ^ 2 - β + 1 / 4 := by ring
      rw [e] at h
      rw [div_le_iff₀ hpos]; linarith
    refine (dsum_le_rich hα0 hβ1 hαβ hLpos.le ha0 hs0 hy hβG hlah).trans ?_
    rw [hsmall, hε, hc]
    linarith
  -- the row inequality
  have hAv : ∀ x : State g N,
      ∑ x', renewal rate N r x x' * vfun α β N L x'.comp ≤ 0.7 * vfun α β N L x.comp := by
    intro x
    rw [renewal_rowsum]
    have hinner : ∀ y : State g N, ∑ x' : State g N, splitProb y.comp x'.comp *
        (if Viable x'.comp then vfun α β N L x'.comp else 0) = dsum α β N L y.comp :=
      fun y => sum_state_split y (fun z => if Viable z then vfun α β N L z else 0)
    simp only [hinner]
    split_ifs with hx
    swap
    · exact mul_nonneg (by norm_num) (vfun_nonneg hα0 β N hLpos.le _)
    obtain ⟨hxN, hxv⟩ := hx
    have hw := wfun_ge_min (β := β) hg hα0 hxv hxN
    rw [vfun, ite_eq_left ⟨hxv, hxN⟩]
    split_ifs with hnormal
    · -- a normal newborn
      have hdisc : ∀ y : Comp g, (geneTotal y : ℝ) < D →
          cycleKernel rate N r x.comp y ≤ η * cycleKernel rate N 0 x.comp y := by
        intro y hy
        have h1 := stepKernel_discount hrate hrpos.le hΛpos hbound hy (N - total x.comp) x.comp
        rw [hΛr] at h1
        have hk : (N : ℝ) / 4 ≤ ((N - total x.comp : ℕ) : ℝ) := by
          rw [Nat.cast_sub hxN]; linarith
        have h2 := discount_pow_le hzpos.le hz1 hk
        have e : (N : ℝ) / 4 * z * Real.log 2 = (J : ℝ) * ℓ := by
          rw [hz, hJ]; push_cast; field_simp
        rw [e] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (stepKernel_nonneg hrate le_rfl _ _ _))
      have hsup : ∀ T : Finset (Comp g),
          ∑ y ∈ T, cycleKernel rate N r x.comp y * wfun α β y ≤ wfun α β x.comp := fun T =>
        stepKernel_supermart hrate hrpos.le (wfun_nonneg hα0 β)
          (scm_supermart_step hg hθ0 hθ1 hq0.le hσ hcoopnn hβ1) _ _ T
      have key := row_bound hrate hrpos.le hxN (dsum α β N L) (wfun α β)
        (dsum_nonneg hα0 β N hLpos.le) (wfun_nonneg hα0 β) hε0 hc0 hB0 hη0 hsup hrich hpoor hdisc
      set w := wfun α β x.comp
      have hεb : ε ≤ 2 * wmax * E := by
        have : L * wmax * Real.exp (-(N : ℝ) / 8) ≤ wmax * E := by
          calc L * wmax * Real.exp (-(N : ℝ) / 8) = wmax * (L * Real.exp (-(N : ℝ) / 8)) := by
                ring
            _ ≤ wmax * E := mul_le_mul_of_nonneg_left hLtail hwmax0
        rw [hε]; linarith
      have hηB : η * B ≤ E * (2 * wmax) := mul_le_mul hηE hB2 hB0 hE0
      have hwE : wmax * E ≤ 2 * wmin / 19602 := by
        calc wmax * E ≤ 2 * (N : ℝ) ^ β * wmin * E := mul_le_mul_of_nonneg_right hwmaxmin hE0
          _ = 2 * wmin * ((N : ℝ) ^ β * E) := by ring
          _ ≤ 2 * wmin * (1 / 19602) := mul_le_mul_of_nonneg_left hNE (by positivity)
          _ = 2 * wmin / 19602 := by ring
      have hcw : c * w ≤ 0.31 * w := mul_le_mul_of_nonneg_right hc31 (wfun_nonneg hα0 β _)
      linarith [key, hεb, hηB, hwE, hcw, hw]
    · -- an oversized newborn
      have key := row_bound_crude hrate hrpos.le hxN (dsum α β N L) hB0 hpoor
      have hLw : L * wmin ≤ L * wfun α β x.comp := mul_le_mul_of_nonneg_left hw hLpos.le
      have hbig : 8 * (N : ℝ) ^ β ≤ 0.7 * L := by
        have hNb : 0 < (N : ℝ) ^ β := pow_pos hNpos β
        have h5 : (32 : ℝ) ≤ (N : ℝ) ^ (β + 2) :=
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ (β + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (N : ℝ) ^ (β + 2) := pow_le_pow_left₀ (by norm_num) hN2 _
        have e : L = (N : ℝ) ^ β * (N : ℝ) ^ (β + 2) := by
          rw [hL, hJ, ← pow_add]; congr 1; omega
        have h6 := mul_le_mul_of_nonneg_left h5 hNb.le
        rw [e]; linarith
      have : 2 * B ≤ 8 * (N : ℝ) ^ β * wmin := by linarith [hB2, hwmaxmin]
      linarith [mul_le_mul_of_nonneg_right hbig hwmin0.le, key, hLw]
  have hle := specRad_le_of_test (renewal_nonneg hrate hrpos.le)
    (fun x => vfun_pos hg hα0 β N hLpos x.comp) (by norm_num) hAv
  linarith

/-- The second inequality of Theorem 3: `324 β³ log(2gM)/(σ₋ 2gM) ≤ 4.4·10³ log(2gM)/(σ₋ (1-q̃)³ g M)`. -/
theorem collapse_rate_le {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    (g M : ℕ) :
    324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) / (min σ 1 * (2 * g * M)) ≤
      4400 * Real.log (2 * g * M) / (min σ 1 * (1 - qEff q σ) ^ 3 * (g * M)) := by
  have hqe1 := qEff_lt_one hq1 hqσ
  have hqe0 : 0 ≤ qEff q σ := qEff_nonneg hq0.le
  set t := 1 - qEff q σ with ht
  have htpos : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hσm : 0 < min σ 1 := lt_min hσ one_pos
  -- `β ≤ 2/t + 1 ≤ 3/t`
  have hβ : (betaExp q σ : ℝ) * t ≤ 3 := by
    have h1 : (betaExp q σ : ℝ) < 2 / t + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 / t + 1) * t = 2 + t := by field_simp
    nlinarith
  have hβ3 : ((betaExp q σ : ℝ) * t) ^ 3 ≤ 27 := by
    have h0 : 0 ≤ (betaExp q σ : ℝ) * t := by positivity
    calc ((betaExp q σ : ℝ) * t) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ h0 hβ 3
      _ = 27 := by norm_num
  rcases Nat.eq_zero_or_pos (g * M) with h0 | hpos
  · have : (g : ℝ) * M = 0 := by exact_mod_cast h0
    have e : (2 : ℝ) * g * M = 0 := by rw [mul_assoc, this, mul_zero]
    rw [e, this]; simp
  have hgM : (1 : ℝ) ≤ g * M := by exact_mod_cast hpos
  have hlog : 0 ≤ Real.log (2 * g * M) := Real.log_nonneg (by nlinarith)
  have hgMpos : (0 : ℝ) < g * M := by linarith
  have h2gM : (0 : ℝ) < 2 * g * M := by linarith
  rw [div_le_div_iff₀ (mul_pos hσm h2gM) (mul_pos (mul_pos hσm (pow_pos htpos 3)) hgMpos)]
  -- both sides carry `log(2gM) σ₋ g M`; compare `324 β³ t³ ≤ 2 · 4400`
  have key : 324 * (betaExp q σ : ℝ) ^ 3 * t ^ 3 ≤ 2 * 4400 := by
    have : (betaExp q σ : ℝ) ^ 3 * t ^ 3 = ((betaExp q σ : ℝ) * t) ^ 3 := by ring
    nlinarith
  have hpos' : 0 ≤ Real.log (2 * g * M) * min σ 1 * (g * M) := by positivity
  have e1 : 324 * (betaExp q σ : ℝ) ^ 3 * Real.log (2 * g * M) * (min σ 1 * t ^ 3 * (g * M)) =
      (324 * (betaExp q σ : ℝ) ^ 3 * t ^ 3) * (Real.log (2 * g * M) * min σ 1 * (g * M)) := by
    ring
  have e2 : 4400 * Real.log (2 * g * M) * (min σ 1 * (2 * g * M)) =
      (2 * 4400) * (Real.log (2 * g * M) * min σ 1 * (g * M)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right key hpos'

open Filter Topology in
/-- **Uniform collapse (Theorem 3, consequence).** Fix `0 < q < 1` and `σ > 0` with
`qσ < 1`. For every `ε > 0` a single cutoff on `N = 2gM` works for all positive gene
counts, exponents in `[0,1]` and admissible cooperation laws. At and above the cutoff,
every discount with `g r ≥ ε` gives spectral radius below one. Hence any nonnegative
renewal root, if it exists, satisfies `0 ≤ g r* < ε`. -/
theorem collapse_uniform {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ)
    (hqσ : q * σ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (g M : ℕ), 0 < g → N₀ ≤ 2 * g * M →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ coop : Comp g → ℝ, CoopAdmissible coop →
      ∀ r : ℝ, ε ≤ g * r →
        specRad (renewal (scmRate θ q σ coop) (2 * g * M) r) < 1 := by
  have hmin : 0 < min σ 1 := lt_min hσ one_pos
  have scaled (a : ℝ) :
      Tendsto (fun n : ℝ => a * Real.log n / n) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero, ← mul_div_assoc] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a
  have large := (scaled (726 * (betaExp q σ : ℝ) ^ 3)).eventually (gt_mem_nhds one_pos)
  have small := (scaled (324 * (betaExp q σ : ℝ) ^ 3)).eventually
    (gt_mem_nhds (mul_pos hε hmin))
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and (large.and small))
  refine ⟨⌈B⌉₊, ?_⟩
  intro g M hg hN θ hθ0 hθ1 coop hcoop r hr
  have hn : B ≤ (2 : ℝ) * g * M := by
    apply (Nat.le_ceil B).trans
    exact_mod_cast hN
  obtain ⟨hpos, hsize, hprice⟩ := hB _ hn
  apply collapse_specRad_lt_one hg hθ0 hθ1 hq0 hq1 hσ hqσ hcoop M
  · simpa only [one_mul] using ((div_lt_iff₀ hpos).mp hsize).le
  · apply le_trans _ hr
    rw [div_le_iff₀ (mul_pos hmin hpos), ← mul_assoc]
    exact ((div_lt_iff₀ hpos).mp hprice).le

end StochasticCorrectorProofs
