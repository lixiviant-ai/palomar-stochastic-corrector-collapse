module

public import StochasticCorrector.Defs

/-!
# The fluid limit: the protocell Eigen threshold

In logarithmic size `s = ln n` the gene fraction of a balanced cell obeys
`df/ds = f (q/h(f) - 1)` with `h(f) = f + (1 - f)/σ`.

* If `q σ > 1` every solution started in `(0, 1]` converges to the plateau
  `f* = (qσ - 1)/(σ - 1)`, exponentially fast.
* If `q σ < 1` every solution started in `[0, 1]` converges to `0`, exponentially fast.

Invariance of the relevant intervals is proved with strict barrier comparison, and convergence with a
Lyapunov function whose derivative is nonpositive.
-/

@[expose] public section

noncomputable section

namespace StochasticCorrectorProofs

open Set Filter Topology Real

set_option linter.unusedSimpArgs false

/-! ### Barrier lemmas -/

/-- Upper barrier: if the field is `≤ 0` just above `c` and `f 0 ≤ c`, then `f ≤ c` for all `s ≥ 0`. -/
theorem barrier_upper {F f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ y, c < y → y ≤ c + δ → F y ≤ 0)
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (F (f s)) s) (h0 : f 0 ≤ c) :
    ∀ s, 0 ≤ s → f s ≤ c := by
  intro T hT
  have key : ∀ ε, 0 < ε → ε * Real.exp T < δ → f T ≤ c + ε * Real.exp T := by
    intro ε hε hεT
    have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) (f := f)
      (f' := fun s => F (f s)) (B := fun s => c + ε * Real.exp s)
      (B' := fun s => ε * Real.exp s)
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf x hx.1).hasDerivWithinAt)
      (by simp only [Real.exp_zero, mul_one]; linarith)
      (fun x => by simpa using ((Real.hasDerivAt_exp x).const_mul ε).const_add c)
      (by
        intro x hx hfx
        have hpos : 0 < ε * Real.exp x := mul_pos hε (Real.exp_pos x)
        have hle : ε * Real.exp x ≤ ε * Real.exp T :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2.le) hε.le
        have h1 : F (f x) ≤ 0 := hF _ (by rw [hfx]; linarith) (by rw [hfx]; linarith)
        linarith)
    exact this ⟨hT, le_rfl⟩
  by_contra hlt
  push Not at hlt
  set d := min (f T - c) δ with hd
  have hdpos : 0 < d := lt_min (by linarith) hδ
  have hE := Real.exp_pos T
  have h1 := key (d / (2 * Real.exp T)) (by positivity)
    (by rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _ hE.ne']
        linarith [min_le_right (f T - c) δ])
  rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _ hE.ne'] at h1
  have : d ≤ f T - c := min_le_left _ _
  linarith

/-- Lower barrier: if the field is `≥ 0` just below `c` and `c ≤ f 0`, then `c ≤ f` for all `s ≥ 0`. -/
theorem barrier_lower {F f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ y, c - δ ≤ y → y < c → 0 ≤ F y)
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (F (f s)) s) (h0 : c ≤ f 0) :
    ∀ s, 0 ≤ s → c ≤ f s := by
  have := barrier_upper (F := fun y => -F (-y)) (f := fun s => -f s) (c := -c) hδ
    (fun y hy1 hy2 => by
      have := hF (-y) (by linarith) (by linarith)
      linarith)
    (fun s hs => by
      have h := (hf s hs).neg
      simp only [neg_neg]
      exact h) (by linarith)
  intro s hs
  have := this s hs
  linarith

/-- A function with nonpositive derivative on `[0, ∞)` is antitone there. -/
theorem antitone_of_hasDerivAt {u u' : ℝ → ℝ} (hu : ∀ s, 0 ≤ s → HasDerivAt u (u' s) s)
    (hneg : ∀ s, 0 ≤ s → u' s ≤ 0) : ∀ s, 0 ≤ s → u s ≤ u 0 := by
  have hanti : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x hx => (hu x hx).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hu x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hu x (le_of_lt hx)).deriv]
      exact hneg x (le_of_lt hx)
  intro s hs
  exact hanti (self_mem_Ici) hs hs

/-- Squeeze: `|f s - L| ≤ K e^{-c s}` with `c > 0` forces `f → L`. -/
theorem tendsto_of_exp_bound {f : ℝ → ℝ} {L K c : ℝ} (hc : 0 < c)
    (h : ∀ s, 0 ≤ s → |f s - L| ≤ K * Real.exp (-(c * s))) : Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => K * Real.exp (-(c * s))) atTop (𝓝 0) := by
    have : Tendsto (fun s => Real.exp (-(c * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
    simpa using this.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Real.norm_eq_abs]; exact h s hs

/-! ### The fluid vector field -/

variable {q σ : ℝ}

theorem fluidH_eq (hσ : σ ≠ 0) (f : ℝ) : fluidH σ f = 1 / σ + (1 - 1 / σ) * f := by
  unfold fluidH; field_simp; ring

/-- The plateau is an equilibrium: `h(f*) = q`. -/
theorem fluidH_plateau (hσ1 : 1 < σ) : fluidH σ (fluidPlateau q σ) = q := by
  unfold fluidH fluidPlateau
  have : σ - 1 ≠ 0 := by linarith
  have : σ ≠ 0 := by linarith
  field_simp; ring

/-- `h(y) - q = (1 - 1/σ)(y - f*)`. -/
theorem fluidH_sub (hσ1 : 1 < σ) (y : ℝ) :
    fluidH σ y - q = (1 - 1 / σ) * (y - fluidPlateau q σ) := by
  unfold fluidH fluidPlateau
  have : σ - 1 ≠ 0 := by linarith
  have : σ ≠ 0 := by linarith
  field_simp; ring

/-- The plateau lies in `(0, 1]` (and in `(0, 1)` when `q < 1`). -/
theorem fluidPlateau_mem (hq1 : q ≤ 1) (hqσ : 1 < q * σ) (hσ1 : 1 < σ) :
    0 < fluidPlateau q σ ∧ fluidPlateau q σ ≤ 1 := by
  unfold fluidPlateau
  have hs : 0 < σ - 1 := by linarith
  constructor
  · exact div_pos (by linarith) hs
  · rw [div_le_one hs]; nlinarith

theorem one_lt_sigma_of (hq0 : 0 < q) (hq1 : q ≤ 1) (hqσ : 1 < q * σ) : 1 < σ := by
  by_contra h; push Not at h; nlinarith

theorem fluidH_pos (hσ : 0 < σ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 < fluidH σ y := by
  unfold fluidH
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]; simp
  · have : 0 < (1 - y) / σ := div_pos (by linarith) hσ
    linarith

/-- **Protocell Eigen threshold, `qσ > 1`.** Every fluid trajectory started in `(0, 1]` converges to
the plateau `f* = (qσ - 1)/(σ - 1)`. -/
theorem fluid_tendsto_plateau (hq0 : 0 < q) (hq1 : q ≤ 1) (hqσ : 1 < q * σ) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 < f 0) (hf1 : f 0 ≤ 1) :
    Tendsto f atTop (𝓝 (fluidPlateau q σ)) := by
  have hσ1 := one_lt_sigma_of hq0 hq1 hqσ
  have hσ0 : 0 < σ := by linarith
  set fs := fluidPlateau q σ with hfs
  obtain ⟨hfs0, hfs1⟩ := fluidPlateau_mem hq1 hqσ hσ1
  set κ := 1 - 1 / σ with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; have : 1 / σ < 1 := by rw [div_lt_one hσ0]; exact hσ1
    linarith
  -- the field in factored form
  have hfield : ∀ y, 0 < fluidH σ y →
      fluidField q σ y = -(κ * y * (y - fs)) / fluidH σ y := by
    intro y hy
    unfold fluidField
    have := fluidH_sub (q := q) hσ1 y
    have h2 : q - fluidH σ y = -(κ * (y - fs)) := by rw [hκ, hfs]; linarith
    have h3 : q / fluidH σ y - 1 = (q - fluidH σ y) / fluidH σ y := by
      rw [sub_div, div_self hy.ne']
    rw [h3, h2]; ring
  have hHpos : ∀ y, 0 ≤ y → 0 < fluidH σ y := by
    intro y hy
    rw [fluidH_eq hσ0.ne']
    have : 0 < 1 / σ := by positivity
    nlinarith
  -- invariance: `min f₀ f* ≤ f ≤ max f₀ f*`
  set m := min (f 0) fs with hm
  set Mx := max (f 0) fs with hMx
  have hm0 : 0 < m := lt_min hf0 hfs0
  have hMx1 : Mx ≤ 1 := max_le hf1 hfs1
  have hupper : ∀ s, 0 ≤ s → f s ≤ Mx := by
    refine barrier_upper one_pos (fun y hy1 _ => ?_) hf (le_max_left _ _)
    have hyfs : fs < y := lt_of_le_of_lt (le_max_right _ _) hy1
    have hy0 : 0 < y := by linarith
    rw [hfield y (hHpos y hy0.le)]
    apply div_nonpos_of_nonpos_of_nonneg _ (hHpos y hy0.le).le
    have : 0 ≤ κ * y * (y - fs) := by have := mul_pos hκ0 hy0; nlinarith
    linarith
  have hlower : ∀ s, 0 ≤ s → m ≤ f s := by
    refine barrier_lower (δ := m / 2) (by positivity) (fun y hy1 hy2 => ?_) hf (min_le_left _ _)
    have hy0 : 0 < y := by linarith
    have hyfs : y < fs := lt_of_lt_of_le hy2 (min_le_right _ _)
    rw [hfield y (hHpos y hy0.le)]
    apply div_nonneg _ (hHpos y hy0.le).le
    have : κ * y * (y - fs) ≤ 0 := by
      have := mul_pos hκ0 hy0; nlinarith
    linarith
  -- Lyapunov function
  set c := κ * m with hc
  have hc0 : 0 < c := mul_pos hκ0 hm0
  set u : ℝ → ℝ := fun s => (f s - fs) ^ 2 * Real.exp (2 * c * s) with hu
  have hu' : ∀ s, 0 ≤ s → HasDerivAt u
      (2 * (f s - fs) * fluidField q σ (f s) * Real.exp (2 * c * s) +
        (f s - fs) ^ 2 * (Real.exp (2 * c * s) * (2 * c))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (f s - fs) ^ 2) (2 * (f s - fs) * fluidField q σ (f s)) s := by
      convert ((hf s hs).sub_const fs).pow 2 using 1; push_cast; ring
    have h2 : HasDerivAt (fun s => Real.exp (2 * c * s)) (Real.exp (2 * c * s) * (2 * c)) s := by
      convert ((hasDerivAt_id' s).const_mul (2 * c)).exp using 1; ring
    exact h1.mul h2
  have hneg : ∀ s, 0 ≤ s → 2 * (f s - fs) * fluidField q σ (f s) * Real.exp (2 * c * s) +
      (f s - fs) ^ 2 * (Real.exp (2 * c * s) * (2 * c)) ≤ 0 := by
    intro s hs
    have hfm := hlower s hs
    have hfM := hupper s hs
    have hy0 : 0 < f s := lt_of_lt_of_le hm0 hfm
    have hH := hHpos (f s) hy0.le
    have hH1 : fluidH σ (f s) ≤ 1 := by
      rw [fluidH_eq hσ0.ne']; nlinarith
    -- `(f - f*) F(f) ≤ -c (f - f*)²`
    have hkey : (f s - fs) * fluidField q σ (f s) ≤ -(c * (f s - fs) ^ 2) := by
      rw [hfield _ hH]
      have hsq : 0 ≤ (f s - fs) ^ 2 := sq_nonneg _
      have e : (f s - fs) * (-(κ * f s * (f s - fs)) / fluidH σ (f s)) =
          -(κ * f s * (f s - fs) ^ 2 / fluidH σ (f s)) := by ring
      rw [e, neg_le_neg_iff]
      have h1 : κ * m * (f s - fs) ^ 2 ≤ κ * f s * (f s - fs) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hsq
        exact mul_le_mul_of_nonneg_left hfm hκ0.le
      have h2 : κ * f s * (f s - fs) ^ 2 ≤ κ * f s * (f s - fs) ^ 2 / fluidH σ (f s) := by
        rw [le_div_iff₀ hH]
        have : 0 ≤ κ * f s * (f s - fs) ^ 2 := by positivity
        nlinarith
      rw [hc]; linarith
    have hE := Real.exp_pos (2 * c * s)
    nlinarith
  have hbound := antitone_of_hasDerivAt hu' hneg
  refine tendsto_of_exp_bound (K := |f 0 - fs|) hc0 (fun s hs => ?_)
  have h1 := hbound s hs
  simp only [hu, mul_zero, Real.exp_zero, mul_one] at h1
  -- `(f s - f*)² ≤ (f 0 - f*)² e^{-2cs}`
  have h2 : (f s - fs) ^ 2 ≤ (|f 0 - fs| * Real.exp (-(c * s))) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * -(c * s) = -(2 * c * s) := by push_cast; ring
    rw [e, Real.exp_neg]
    rw [le_mul_inv_iff₀ (Real.exp_pos _)]
    exact h1
  have h3 : 0 ≤ |f 0 - fs| * Real.exp (-(c * s)) := by positivity
  calc |f s - fs| = Real.sqrt ((f s - fs) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((|f 0 - fs| * Real.exp (-(c * s))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = |f 0 - fs| * Real.exp (-(c * s)) := Real.sqrt_sq h3

/-- **Protocell Eigen threshold, `qσ < 1`.** Every fluid trajectory started in `[0, 1]` converges
to `0`. -/
theorem fluid_tendsto_zero (hq0 : 0 ≤ q) (hq1 : q < 1) (hσ : 0 < σ) (hqσ : q * σ < 1)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (fluidField q σ (f s)) s) (hf0 : 0 ≤ f 0)
    (hf1 : f 0 ≤ 1) : Tendsto f atTop (𝓝 0) := by
  -- `h ≥ hmin := min 1 (1/σ) > q` on `[0, 1]`
  set hmin := min 1 (1 / σ) with hhmin
  have hqs : q < 1 / σ := by rw [lt_div_iff₀ hσ]; linarith
  have hmq : q < hmin := lt_min hq1 hqs
  have hmpos : 0 < hmin := lt_of_le_of_lt hq0 hmq
  have hHge : ∀ y, 0 ≤ y → y ≤ 1 → hmin ≤ fluidH σ y := by
    intro y h0 h1
    rw [fluidH_eq hσ.ne']
    rcases le_total 1 (1 / σ) with h | h
    · have : min 1 (1 / σ) = 1 := min_eq_left h
      rw [hhmin, this]; nlinarith
    · have : min 1 (1 / σ) = 1 / σ := min_eq_right h
      rw [hhmin, this]; nlinarith
  -- just above `1` the field is still negative
  set δ := (1 - q) * σ / (1 + σ) with hδ
  have hδ0 : 0 < δ := by
    have : 0 < 1 - q := by linarith
    rw [hδ]; exact div_pos (mul_pos this hσ) (by linarith)
  have hHgeq : ∀ y, 0 ≤ y → y ≤ 1 + δ → q < fluidH σ y := by
    intro y h0 h1
    rcases le_total y 1 with hy | hy
    · exact lt_of_lt_of_le hmq (hHge y h0 hy)
    · -- `h(y) = 1 + (y - 1)(1 - 1/σ) ≥ 1 - (y-1)/σ ≥ 1 - δ/σ > q`
      unfold fluidH
      have e : y + (1 - y) / σ = 1 + (y - 1) - (y - 1) / σ := by ring
      rw [e]
      have h2 : (y - 1) / σ ≤ δ / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
      have h3 : δ / σ = (1 - q) / (1 + σ) := by rw [hδ]; field_simp
      have h4 : (1 - q) / (1 + σ) < 1 - q := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
  have hFneg : ∀ y, 0 < y → y ≤ 1 + δ → fluidField q σ y ≤ 0 := by
    intro y h0 h1
    have hq := hHgeq y h0.le h1
    have hHp : 0 < fluidH σ y := lt_of_le_of_lt hq0 hq
    unfold fluidField
    apply mul_nonpos_of_nonneg_of_nonpos h0.le
    rw [sub_nonpos, div_le_one hHp]; exact hq.le
  -- invariance of `[0, f₀]`
  have hupper : ∀ s, 0 ≤ s → f s ≤ f 0 := by
    refine barrier_upper (δ := δ) hδ0 (fun y hy1 hy2 => hFneg y (by linarith) (by linarith)) hf
      le_rfl
  -- just below `0` the field is nonnegative: there `h(y) > q`
  set k := |1 - 1 / σ| with hk
  have hk0 : 0 ≤ k := abs_nonneg _
  set δ' := (1 / σ - q) / (1 + k) with hδ'
  have hδ'0 : 0 < δ' := div_pos (by linarith) (by linarith)
  have hlower : ∀ s, 0 ≤ s → 0 ≤ f s := by
    refine barrier_lower (δ := δ') hδ'0 (fun y hy1 hy2 => ?_) hf hf0
    have hyabs : |y| ≤ δ' := by rw [abs_of_neg hy2]; linarith
    have h1 : -(k * |y|) ≤ (1 - 1 / σ) * y := by
      rw [hk, ← abs_mul]; exact neg_abs_le _
    have h2 : k * |y| ≤ k * δ' := mul_le_mul_of_nonneg_left hyabs hk0
    have h3 : k * δ' < 1 / σ - q := by
      rw [hδ', mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    have hqh : q < fluidH σ y := by rw [fluidH_eq hσ.ne']; linarith
    have hH : 0 < fluidH σ y := lt_of_le_of_lt hq0 hqh
    unfold fluidField
    have : q / fluidH σ y ≤ 1 := by rw [div_le_one hH]; exact hqh.le
    nlinarith
  -- Lyapunov function `f e^{c s}` with `c = 1 - q/hmin`
  set c := 1 - q / hmin with hc
  have hc0 : 0 < c := by rw [hc, sub_pos, div_lt_one hmpos]; exact hmq
  set u : ℝ → ℝ := fun s => f s * Real.exp (c * s) with hu
  have hu' : ∀ s, 0 ≤ s → HasDerivAt u
      (fluidField q σ (f s) * Real.exp (c * s) + f s * (Real.exp (c * s) * c)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      convert ((hasDerivAt_id' s).const_mul c).exp using 1; ring
    exact (hf s hs).mul h2
  have hneg : ∀ s, 0 ≤ s →
      fluidField q σ (f s) * Real.exp (c * s) + f s * (Real.exp (c * s) * c) ≤ 0 := by
    intro s hs
    have h0 := hlower s hs
    have h1 : f s ≤ 1 := (hupper s hs).trans hf1
    have hH := hHge (f s) h0 h1
    have hHp : 0 < fluidH σ (f s) := lt_of_lt_of_le hmpos hH
    have hkey : fluidField q σ (f s) ≤ -(c * f s) := by
      unfold fluidField
      have : q / fluidH σ (f s) ≤ q / hmin := div_le_div_of_nonneg_left hq0 hmpos hH
      rw [hc]; nlinarith
    have hE := Real.exp_pos (c * s)
    nlinarith
  have hbound := antitone_of_hasDerivAt hu' hneg
  refine tendsto_of_exp_bound (K := f 0) hc0 (fun s hs => ?_)
  have h1 := hbound s hs
  simp only [hu, mul_zero, Real.exp_zero, mul_one] at h1
  rw [sub_zero, abs_of_nonneg (hlower s hs), Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  exact h1

end StochasticCorrectorProofs
