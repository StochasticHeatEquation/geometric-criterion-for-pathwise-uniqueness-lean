import Unified.Local16.BackLimit

/-! The supremum of the backward iterates has the required conditional
bound also for unbounded initial weights. -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} {s t : ℝ≥0} {B : Set Ω}
  {f : ℝ≥0 × Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ≥0∞}

def backSum (f : ℝ≥0 × Ω → ℝ≥0∞) (s t : ℝ≥0) (ω : Ω) := ⨆ n, back f t n (s,ω)

omit m in
theorem back_mono (f : ℝ≥0 × Ω → ℝ≥0∞) (t : ℝ≥0) : Monotone (back f t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro p
    rw [back,back]
    exact le_self_add
  | succ n ih =>
    intro p
    conv_lhs => rw [back]
    conv_rhs => rw [back]
    exact add_le_add le_rfl (lintegral_mono fun r => mul_le_mul_left (ih (r,p.2)) _)

theorem backSum_meas (hf : Measurable f) (s t : ℝ≥0) : Measurable (backSum f s t) :=
  Measurable.iSup fun n => (back_meas hf t n).comp (measurable_prodMk_left (x := s))

theorem back_weight [IsFiniteMeasure P] (hw : ∀ r, Measurable (W r))
    (hf : Measurable[F.predictable] f) (hd : Dissipates F P W f)
    (hst : s ≤ t) (hb : MeasurableSet[F s] B)
    {g : Ω → ℝ≥0∞} (hg : Measurable[F s] g) :
    (∫⁻ ω in B, W t ω * backSum f s t ω * g ω ∂P) ≤ ∫⁻ ω in B, W s ω * g ω ∂P := by
  have hm := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hu : Measurable (fun ω => W t ω * backSum f s t ω) := (hw t).mul (backSum_meas hm s t)
  refine weight_test hu (hw s) (fun A hA => ?_) hg hb
  have h (n) : Measurable (fun ω => W t ω * back f t n (s,ω)) :=
    (hw t).mul ((back_meas hm t n).comp measurable_prodMk_left)
  have h' : Monotone (fun n ω => W t ω * back f t n (s,ω)) :=
    fun i j hij ω => mul_le_mul_right (back_mono f t hij (s,ω)) _
  simp only [backSum,ENNReal.mul_iSup]
  rw [lintegral_iSup h h']
  exact iSup_le fun n => back_bound hw hf hd n hst hA

end Unified.Local16
