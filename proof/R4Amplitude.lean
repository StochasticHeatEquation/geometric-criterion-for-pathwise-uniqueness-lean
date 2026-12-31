import L08Weak.CMWhiteWeakResult
import L08Weak.CMStableWeakResult
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

def slopeTerm (b : Strong.Fixed a) (γ : ℝ) (u v : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  (amplitude b.scheme γ v t ω y : ℝ) - (amplitude b.scheme γ u t ω y : ℝ)

theorem slope_pred (b : Strong.Fixed a) (γ : ℝ) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) : Tail.Pred F (slopeTerm b γ u v) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm {w : Paths.Field Ω} (hp : Paths.PredictableField F.predictable w) :
      Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (amplitude b.scheme γ w p.1.1 p.1.2 p.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (amplitude_pred b.scheme γ hp)
  exact (hm hv).sub (hm hu)

theorem power_increment {r s ξ : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : 0 ≤ r) (hs : r ≤ s) :
    |(((s+ξ)^γ - ξ^γ).toNNReal : ℝ) - (((r+ξ)^γ-ξ^γ).toNNReal : ℝ)| ≤ (s-r)^γ := by
  have er := Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left hr) hg
  have es := Real.rpow_le_rpow (add_nonneg hr hξ.le) (add_le_add_left hs ξ) hg
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (er.trans es)),Real.coe_toNNReal _ (sub_nonneg.mpr er),
    sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr es)]
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hs) (add_nonneg hr hξ.le) hg hg'
  rw [show s-r+(r+ξ)=s+ξ by ring] at h
  exact sub_le_iff_le_add.mpr h

omit m in
theorem slope_bound (b : Strong.Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {t : ℝ≥0} {ω : Ω} {y : ℝ} (h : u t ω y ≤ v t ω y) :
    |slopeTerm b γ u v t ω y| ≤ ((v t ω y - u t ω y : ℝ≥0) : ℝ)^γ := by
  by_cases hy : y ∈ b.A
  · simp only [slopeTerm,Strong.Fixed.scheme,amplitude,hy,ite_true,NNReal.coe_sub h]
    exact power_increment b.pos hg hg' (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr h)
  simp only [slopeTerm,Strong.Fixed.scheme,amplitude,hy,ite_false,sub_self,abs_zero]
  exact Real.rpow_nonneg (NNReal.coe_nonneg _) _

end DotCM.Fields
#check @DotCM.Fields.slope_pred
#print axioms DotCM.Fields.slope_pred
#check @DotCM.Fields.power_increment
#print axioms DotCM.Fields.power_increment
#check @DotCM.Fields.slope_bound
#print axioms DotCM.Fields.slope_bound
