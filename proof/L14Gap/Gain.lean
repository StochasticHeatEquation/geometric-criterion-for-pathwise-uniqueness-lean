import L14Gap.Single
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
namespace SHEUnified.L14Gain
variable {α γ x u v s t : ℝ}


def frac (γ r : ℝ) := (1+r)^γ - r^γ
def rate (α γ s x : ℝ) := ((x+s)^γ - s^γ)^α

theorem frac_pos (hg : 0 < γ) (hs : 0 ≤ s) : 0 < frac γ s :=
  sub_pos.mpr (Real.rpow_lt_rpow hs (by linarith) hg)

theorem frac_anti (hg : 0 < γ) (lt : γ < 1) : AntitoneOn (frac γ) (Ici 0) := by
  have der (x : ℝ) (hx : 0 < x) : HasDerivAt (frac γ)
      (1 * γ * (1+x)^(γ-1) - γ * x^(γ-1)) x :=
    (((hasDerivAt_id' x).const_add 1).rpow_const (Or.inl (by dsimp; positivity))).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · unfold frac
    exact ((continuous_const.add continuous_id').rpow_const
      (fun _ => Or.inr hg.le)).continuousOn.sub
      ((continuous_id'.rpow_const (fun _ => Or.inr hg.le)).continuousOn)
  · rw [interior_Ici]
    exact fun x hx => (der x hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx
  rw [(der x hx).deriv,one_mul,sub_nonpos]
  refine mul_le_mul_of_nonneg_left ?_ hg.le
  have hp : 0 < x := hx
  rw [show γ-1 = -(1-γ) by ring,Real.rpow_neg (by positivity),Real.rpow_neg hp.le]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.rpow_le_rpow hp.le (by linarith) (by linarith))

theorem rate_repr (ha : 0 < α) (hg : 0 < γ) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    rate α γ s x = frac γ (s/x)^α * x^(α*γ) := by
  rcases hx.eq_or_lt with he|hx
  · subst x
    simp [rate,Real.zero_rpow ha.ne',Real.zero_rpow (mul_pos ha hg).ne']
  unfold rate
  rw [mul_comm α γ,Real.rpow_mul hx.le,← Real.mul_rpow
    (frac_pos hg (div_nonneg hs hx.le)).le (Real.rpow_nonneg hx.le _)]
  unfold frac
  rw [sub_mul,← Real.mul_rpow (by positivity) hx.le,← Real.mul_rpow (by positivity) hx.le,
    add_mul,one_mul,div_mul_cancel₀ _ hx.ne']

theorem rate_super (ha : 0 < α) (hg : 0 < γ) (lt : γ < 1) (hj : 1 ≤ α*γ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    rate α γ s u + rate α γ s v ≤ rate α γ s (u+v) := by
  let C := frac γ (s/(u+v))^α
  have hh : 0 ≤ C := Real.rpow_nonneg (frac_pos hg (by positivity)).le _
  have bound (x : ℝ) (hx : 0 ≤ x) (he : x ≤ u+v) : rate α γ s x ≤ C * x^(α*γ) := by
    rw [rate_repr ha hg hs hx]
    rcases hx.eq_or_lt with z|hx
    · subst x
      rw [Real.zero_rpow (mul_pos ha hg).ne',mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (frac_pos hg (div_nonneg hs hx.le)).le ?_ ha.le) (by positivity)
    exact frac_anti hg lt (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (div_le_div_of_nonneg_left hs hx he)
  rw [rate_repr ha hg hs (add_nonneg hu hv)]
  refine (add_le_add (bound u hu (by linarith)) (bound v hv (by linarith))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.add_rpow_le_rpow_add hu hv hj) hh

theorem excess_lower (ha : 0 < α) (hg : 0 < γ) (lt : γ < 1) (hj : 1 ≤ α*γ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((2:ℝ)^γ-1)^α * v^(α*γ) ≤
      rate α γ s (u+v) - rate α γ s u + ((2:ℝ)^γ-1)^α * s^(α*γ) := by
  have hi : frac γ 1 = (2:ℝ)^γ-1 := by simp [frac,one_add_one_eq_two]
  have pos : 0 ≤ ((2:ℝ)^γ-1)^α := by
    rw [← hi]
    exact Real.rpow_nonneg (frac_pos hg zero_le_one).le _
  have l : rate α γ s v ≤ rate α γ s (u+v) - rate α γ s u :=
    le_sub_iff_add_le'.mpr (rate_super ha hg lt hj hs hu hv)
  rcases le_or_gt v s with le|le
  · have nn : 0 ≤ rate α γ s v := by
      rw [rate_repr ha hg hs hv]
      exact mul_nonneg (Real.rpow_nonneg (frac_pos hg (div_nonneg hs hv)).le _)
        (Real.rpow_nonneg hv _)
    exact le_add_of_nonneg_of_le (nn.trans l) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hv le (mul_pos ha hg).le) pos)
  apply le_add_of_le_of_nonneg _ (mul_nonneg pos (Real.rpow_nonneg hs _))
  apply le_trans _ l
  rw [rate_repr ha hg hs hv,← hi]
  refine mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (frac_pos hg zero_le_one).le ?_ ha.le) (Real.rpow_nonneg hv _)
  exact frac_anti hg lt (mem_Ici.mpr (div_nonneg hs hv)) (mem_Ici.mpr zero_le_one)
    ((div_le_one (hs.trans_lt le)).mpr le.le)

end SHEUnified.L14Gain
end
#print axioms SHEUnified.L14Gain.rate_super
#print axioms SHEUnified.L14Gain.excess_lower
