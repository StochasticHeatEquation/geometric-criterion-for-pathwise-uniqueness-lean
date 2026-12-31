import CMChangeGiven
import Unified.Local17.ZoomRescaled

/-! The ordered, positive-weight part of the real two-reader difference.
Its restored value agrees everywhere with the physical masked difference.
The order and source equation must still be proved on the relevant event. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

open Unified.Local17

theorem restore_focus {h : ℝ≥0} (hh : 0 < h) (k x : ℝ) (μ : Strong.State) :
    restore h (k+1/2) x (Physical.focus h k x μ).toMeasure = μ.toMeasure := by
  have h0 : (0:ℝ) < h := hh
  let f := fun y : ℝ => x + Real.sqrt h * y
  have mf : Measurable f := by unfold f; fun_prop
  have hf : Function.Surjective f := by
    intro y
    exact ⟨(y-x)/Real.sqrt h,by simp only [f,mul_div_cancel₀ _ (Real.sqrt_pos.mpr h0).ne',
      add_sub_cancel]⟩
  have m1 : ENNReal.ofReal ((h:ℝ)^(k+1/2)) * ENNReal.ofReal ((h:ℝ)^(-k-1/2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add h0,
      show k+1/2+(-k-1/2)=0 by ring,Real.rpow_zero,ENNReal.ofReal_one]
  ext A hA
  change (ENNReal.ofReal ((h:ℝ)^(k+1/2)) •
    (Physical.focus h k x μ).toMeasure.map f) A = _
  rw [smul_apply,smul_eq_mul,Measure.map_apply mf hA,Zoom.focus_apply hh k x μ (mf hA)]
  change _ * (_ * μ.toMeasure (f '' (f ⁻¹' A))) = _
  rw [Set.image_preimage_eq A hf,← mul_assoc,m1,one_mul]

def restricted (w : WhiteData → ℝ) (X Y : WhiteData → Strong.State)
    (z : WhiteData) : Strong.State :=
  ⟨delta w X Y z,by
    classical
    unfold delta
    split
    · exact ⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top _ _)⟩
    · infer_instance⟩

def relative (r : Strong.Reader WhiteData) (μ : Strong.State) (s h : ℝ≥0)
    (k x : ℝ) (w : WhiteData → ℝ) : Paths.Process Ω := fun v ω =>
  let t := s+h*v
  let X := atState r μ t
  Physical.focus h k x (restricted w X (X ∘ edit (physical s h x)) (whiteRecord W ω))

theorem relative_adapted (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s h : ℝ≥0) (k x : ℝ)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w) (v : ℝ≥0) :
    Measurable[F (s+h*v)] (relative W r μ s h k x w v) := by
  let t := s+h*v
  let X := atState r μ t
  let Y := X ∘ edit (physical s h x)
  have mx := state_known W hξ hγ hr μ t
  have md : Measurable[arrayPast W t] (delta w X Y) :=
    delta_meas (mw.mono (arrayPast_mono W (le_add_of_nonneg_right (by positivity))) le_rfl)
      mx (mx.comp (edit_past W t (physical s h x)))
  have mk : Measurable[arrayPast W t] (restricted w X Y) := md.subtype_mk
  exact (Physical.focus_meas h k x).comp (mk.comp (array_known W t))

theorem relative_zero (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (k x : ℝ)
    (w : WhiteData → ℝ) : ∀ᵐ ω ∂P, relative W r μ s h k x w 0 ω = 0 := by
  obtain ⟨hv,hs,_⟩ := physical_bounds s hh x
  filter_upwards [from_same_start W hξ hγ hr μ (physical s h x) hv hs] with ω hw
  have he : atState r μ s (edit (physical s h x) (whiteRecord W ω)) =
      atState r μ s (whiteRecord W ω) := hw.1
  simp only [relative,mul_zero,add_zero]
  rw [show restricted w (atState r μ s) (atState r μ s ∘ edit (physical s h x))
       (whiteRecord W ω) = 0 by
        apply Subtype.ext
        change delta w (atState r μ s) (atState r μ s ∘ edit (physical s h x)) (whiteRecord W ω) = 0
        simp [delta,he], Physical.focus_zero]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem relative_restore {h : ℝ≥0} (hh : 0 < h) (s : ℝ≥0) (k x : ℝ)
    (r : Strong.Reader WhiteData) (μ : Strong.State) (w : WhiteData → ℝ) (v : ℝ≥0) (ω : Ω) :
    let X := atState r μ (s+h*v)
    delta w X (X ∘ edit (physical s h x)) (whiteRecord W ω) =
      restore h (k+1/2) x (relative W r μ s h k x w v ω).toMeasure := by
  intro X
  exact (restore_focus hh k x
    (restricted w X (X ∘ edit (physical s h x)) (whiteRecord W ω))).symm

end DotCM.Mix
#check @DotCM.Mix.restore_focus
#print axioms DotCM.Mix.restore_focus
#check @DotCM.Mix.relative_adapted
#print axioms DotCM.Mix.relative_adapted
#check @DotCM.Mix.relative_zero
#print axioms DotCM.Mix.relative_zero
#check @DotCM.Mix.relative_restore
#print axioms DotCM.Mix.relative_restore
