import Unified.VisitPair.Scale
import CriticalZoom

/- A representation on an arbitrary physical space suffices to verify the
unit-law premise. The two focused endpoints must be realized on the same
future record. Separate marginal equalities are intentionally insufficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16 Local18.Focus

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Type*} [MeasurableSpace D] {ρ : Measure D}
    {R : Ω → D} {f : State × D → State} {X Y : Paths.Process Ω}
    {u k x H C c : ℝ} {μ ν : State}

def unitPay (f : State × D → State) (u k x H C c : ℝ) (μ ν : State) (i : D) :=
  income unit (heat H 0) C c 1 (focus u k x (f (μ+ν,i))) (focus u k x (f (μ,i)))

theorem unitPay_meas (mf : Measurable f) (u k x H C c : ℝ) (μ ν : State) :
    Measurable (unitPay f u k x H C c μ ν) := by
  have mu (σ : State) : Measurable (fun i => focus u k x (f (σ,i))) :=
    (CriticalGeometry.zoomJoint u k).comp
      ((mf.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  exact Measurable.ite
    ((measurableSet_le ((meas_heat H 0).comp (mu μ)) measurable_const).inter
      (measurableSet_le measurable_const ((meas_mass unit_meas).comp (mu (μ+ν)))))
    (((meas_mass unit_meas).comp (mu (μ+ν))).sub ((meas_mass unit_meas).comp (mu μ)))
    measurable_const

omit [IsProbabilityMeasure P] in
theorem unitPay_integral (mf : Measurable f) (hp : MeasurePreserving R P ρ)
    (p : Pair P F X Y (total (focus u k x ν)))
    (hu : ∀ᵐ ω ∂P, X 1 ω = focus u k x (f (μ+ν,R ω)))
    (hl : ∀ᵐ ω ∂P, Y 1 ω = focus u k x (f (μ,R ω))) (H C c : ℝ) :
    (∫ i, unitPay f u k x H C c μ ν i ∂ρ) = firstObs P X Y H C c := by
  have mg : MeasurableSet (firstEvent X Y H C c) :=
    (measurableSet_le ((meas_heat H 0).comp ((p.ay 1).mono (F.le _) le_rfl))
      measurable_const).inter (measurableSet_le measurable_const
        ((meas_mass unit_meas).comp ((p.ax 1).mono (F.le _) le_rfl)))
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (unitPay_meas mf u k x H C c μ ν).aestronglyMeasurable, firstObs, ← integral_indicator mg]
  apply integral_congr_ae
  filter_upwards [hu,hl] with ω hx hy
  by_cases h : heat H 0 (Y 1 ω) ≤ C ∧ c ≤ mass unit (X 1 ω)
  · rw [indicator_of_mem (show ω ∈ firstEvent X Y H C c from h)]
    simp only [unitPay,income,← hx,← hy,mul_one,ite_eq_left h,Z]
  · rw [indicator_of_notMem (show ω ∉ firstEvent X Y H C c from h)]
    simp only [unitPay,income,← hx,← hy,mul_one,ite_eq_right h]

variable [F.IsComplete P] [F.IsRightContinuous]
    {α γ C₂ A E L a δ : ℝ} {v v' : Paths.Field Ω}
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}

theorem focused_first (mf : Measurable f) (hp : MeasurePreserving R P ρ)
    (Xeq : SchemePath d b.scheme γ (focus u k x μ + focus u k x ν) X v)
    (Yeq : SchemePath d b.scheme γ (focus u k x μ) Y v')
    (hu : ∀ᵐ ω ∂P, X 1 ω = focus u k x (f (μ+ν,R ω)))
    (hl : ∀ᵐ ω ∂P, Y 1 ω = focus u k x (f (μ,R ω)))
    (hH : 32 ≤ H) (ha : 0 ≤ a) (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (r : FirstCut A E (heatKernel H 0) L)
    (hm : heat (2*H+4) 0 (focus u k x μ) ≤ C₂) (hs : supported (focus u k x ν))
    (hz : total (focus u k x ν) ≤ 1)
    (modified : 0 < total (focus u k x ν) →
      ∀ ε ∈ Icc (0:ℝ) E, A * total (focus u k x ν) ≤ inc P X Y 1 (firstTest H ε))
    (short : 0 < total (focus u k x ν) →
      shortRequest P X Y 1 (cutTest r.c) L a (total (focus u k x ν)) δ) :
    r.c*total (focus u k x ν) - firstError r.c δ ≤
      ∫ i, unitPay f u k x H r.U r.c μ ν i ∂ρ := by
  rw [unitPay_integral mf hp (pair_of_paths (b:=b) Xeq Yeq) hu hl]
  exact first_same_input (b:=b) Xeq Yeq hH ha hL hd r hm hs hz
    (fun _ _ _ => modified) short

end Unified.VisitPair
