import CMMarkTurn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalitiesPow

/-! A uniform positive gain for the prescribed lower-to-upper quantile
edit, plus scalar estimates on the active part of the regularized
coefficient. The cutoff in the lower bound is independent of ξ. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def gain (c : ℝ) := width a c / 2 / a.val

theorem gain_pos (hc : 1 < c) : 0 < gain a c :=
  div_pos (div_pos (width_pos a hc) (by norm_num)) (zero_lt_one.trans a.property.1)

theorem gain_bounds (hc : 1 < c) (hz : z ∈ Icc 1 c) (hl : rank a c z < 1/2) :
    gain a c ≤ unrank a c (rank a c z + 1/2) - z ∧
    unrank a c (rank a c z + 1/2) - z ≤ c-1 := by
  let y := unrank a c (rank a c z + 1/2)
  have hy : y ∈ Icc 1 c := by
    unfold y
    rw [← (exchange_up a hc hz hl).2]
    exact exchange_in a hc hz
  have hzy : z < y := (exchange_up a hc hz hl).1.trans_eq (exchange_up a hc hz hl).2
  have ha := zero_lt_one.trans a.property.1
  have e : rank a c y = rank a c z + 1/2 := rank_after a hc (by linarith)
  have hd : ∀ t ∈ Ici (1:ℝ), HasDerivWithinAt (fun t => t^(-a.val))
      (-a.val * t^(-a.val-1)) (Ici 1) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht).ne')).hasDerivWithinAt
  have hb : ∀ t ∈ Ici (1:ℝ), ‖-a.val * t^(-a.val-1)‖ ≤ a.val := by
    intro t ht
    have h0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos (Real.rpow_pos_of_pos h0 _)]
    exact mul_le_of_le_one_right ha.le (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith))
  have hdiff := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show z ∈ Ici 1 from hz.1) (show y ∈ Ici 1 from hy.1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hzy)] at hdiff
  have hw := width_pos a hc
  rw [rank,rank] at e
  field_simp at e
  change gain a c ≤ y-z ∧ y-z ≤ c-1
  refine ⟨(div_le_iff₀' ha).mpr ?_,sub_le_sub hy.2 hz.1⟩
  unfold width at *
  linarith [neg_le_abs (y^(-a.val)-z^(-a.val))]

def active (ξ γ r : ℝ) := (r+ξ)^γ-ξ^γ

theorem active_bounds {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : 0 ≤ r) : 0 ≤ active ξ γ r ∧ active ξ γ r ≤ r^γ := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hξ (le_add_of_nonneg_left hr) hg),?_⟩
  exact sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hr hξ hg hg')

theorem cutoff_estimate {ξ γ q R r : ℝ} (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hq : 1 < q) (hR : 0 < R) (hr : 0 ≤ r) :
    r ≤ R^(1-γ)*(active ξ γ r+ξ^γ) + R^(1-q)*r^q := by
  have h0 := (active_bounds hξ hg hg' hr).1
  rcases hr.eq_or_lt with e|h
  · subst r; positivity
  rcases le_total r R with h1|h1
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ = r^(1-γ)*r^γ := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := by
        unfold active
        rw [sub_add_cancel]
        exact mul_le_mul (Real.rpow_le_rpow hr h1 (sub_nonneg.mpr hg'))
          (Real.rpow_le_rpow hr (le_add_of_nonneg_right hξ) hg) (by positivity) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ = r^(1-q)*r^q := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR h1 (sub_nonpos.mpr hq.le)) (by positivity)

end DotCM.Gate
#check @DotCM.Gate.gain_pos
#print axioms DotCM.Gate.gain_pos
#check @DotCM.Gate.gain_bounds
#print axioms DotCM.Gate.gain_bounds
#check @DotCM.Gate.active_bounds
#print axioms DotCM.Gate.active_bounds
#check @DotCM.Gate.cutoff_estimate
#print axioms DotCM.Gate.cutoff_estimate
