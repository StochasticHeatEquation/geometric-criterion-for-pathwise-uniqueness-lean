import Unified.Theory03.PowerShortInterval
import Unified.Theory15.WeakBoundaryBoxes
import SHEUnified.ZoomAccessEvent
import Unified.Local17.OrderedWeakKernel
import Actual.FullSolution

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Local17.Physical Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

def shortWidth (J : Set ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, y-x ≤ Real.sqrt t

def enlarge (J : Set ℝ) (R t : ℝ) : Set ℝ :=
  J + Ioo (-(4*R*Real.sqrt t)) (4*R*Real.sqrt t)

def shortBound {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (μ : FM) (k C R : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.OrdConnected → shortWidth J t →
    P.real {w | 0 < (X t.toNNReal w).toMeasure J} ≤
      C * t^(-(k+1/2)) * gapPair μ t (enlarge J R t)

theorem charge_nonneg (μ : FM) (t : ℝ) (A : Set ℝ) : 0 ≤ gapPair μ t A :=
  integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _

theorem short_hull {t : ℝ} {J : Set ℝ} (ne : J.Nonempty) (w : shortWidth J t) :
    ∃ a, J ⊆ Icc a (a + Real.sqrt t) := by
  obtain ⟨z,hz⟩ := ne
  have b : BddBelow J := ⟨z-Real.sqrt t, fun x hx => by linarith [w x hx z hz]⟩
  refine ⟨sInf J, fun x hx => ⟨csInf_le b hx, ?_⟩⟩
  have h : x - Real.sqrt t ≤ sInf J :=
    le_csInf ⟨z,hz⟩ (fun y hy => by linarith [w y hy x hx])
  linarith

open Unified.Theory08.ZoomHeat in
theorem short_image {J : Set ℝ} {t a : ℝ} (ht : 0 < t) (ne : J.Nonempty)
    (sub : J ⊆ Icc a (a + Real.sqrt t)) (R : ℝ) :
    Ioo (0-4*R) (1+4*R) ⊆ coord t a '' enlarge J (R+1) t := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨hz₀,hz₁⟩ := sub hz
  have hr := Real.sqrt_pos.mpr ht
  rintro y ⟨hy,hy'⟩
  refine ⟨a + y*Real.sqrt t, ⟨z,hz,a + y*Real.sqrt t - z, ?_, by ring⟩, ?_⟩
  · constructor
    · linarith only [mul_lt_mul_of_pos_right hy hr,hz₁,hr]
    · linarith only [mul_lt_mul_of_pos_right hy' hr,hz₀,hr]
  rw [coord,add_sub_cancel_left,mul_div_cancel_right₀ _ hr.ne']

variable {α γ : ℝ} {K : Law}

theorem kernel_short_all (h : actualLaw.{v} K α γ) :
    ∃ D R : ℝ, 0 < D ∧ 4 ≤ R ∧ ∀ t : ℝ, 0 < t → ∀ μ : FM, ∀ J : Set ℝ,
      shortWidth J t →
      (K t.toNNReal μ).real {ν : FM | 0 < ν.toMeasure J} ≤
        D * t^(-(powerIndex α γ+1/2)) * gapPair μ t (enlarge J R t) := by
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states h).1
  obtain ⟨D,R,hD,hR,unit⟩ := power_unit_survival h
  refine ⟨D,R+1,hD,by linarith,?_⟩
  intro t ht μ J w
  rcases J.eq_empty_or_nonempty with rfl|ne
  · have em : {ν : FM | 0 < ν.toMeasure ∅} = ∅ := by ext; simp
    rw [em, measureReal_empty]
    exact mul_nonneg (by positivity) (charge_nonneg _ _ _)
  obtain ⟨a,sub⟩ := short_hull ne w
  have hs := power_cell_event (actual_scaling h) ht
    (show a + Real.sqrt t - a ≤ Real.sqrt t by linarith) μ
  let k := powerIndex α γ
  have hu := unit (Theory08.ZoomHeat.state μ t k a) 0 1 (by norm_num)
  have sub' : {ν : FM | 0 < ν.toMeasure J} ⊆
      {ν : FM | 0 < ν.toMeasure (Icc a (a + Real.sqrt t))} :=
    fun ν hv => lt_of_lt_of_le hv (measure_mono sub)
  refine (measureReal_mono sub').trans ((hs.trans hu).trans ?_)
  rw [show -(powerIndex α γ+1/2) = -k-1/2 by unfold k; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (power_charge μ ht a k isOpen_Ioo.add_left.measurableSet (short_image ht ne sub R)) hD.le

theorem original_law {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (sol : Theory15.BoundaryPower P F μ X u K α γ) :
    actualLaw.{v} K α γ ∧ Adapted F X ∧ ∀ t, P.map (X t) = K t μ := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
  · exact ⟨white_actual_law.{v} h.admissible,
      (SHEClosed.Actual.Regularity.gaussian_paths h).adapted,
      Shift.white_from_state (Local17.Zoom.start_of_weak h)⟩
  · exact ⟨jump_actual_law.{v} (a:=δ) h.admissible,
      (SHEClosed.Actual.Regularity.stable_paths h).adapted,
      Shift.jump_from_state (Local17.Zoom.Jump.start_of_local h)⟩

/-- The constants come before the basis, law kernel, start and observation.
OrdConnected includes open, half-open, singleton and empty intervals. -/
theorem interval_power_survival (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C R : ℝ, 0 < C ∧ 4 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law},
        Theory15.BoundaryPower P F μ X u K α γ →
        shortBound P X μ (powerIndex α γ) C R := by
  obtain ⟨L,hL,_⟩ := SHEUnified.ZoomAccess.zoom_access_power.{0} ha hg
  obtain ⟨C,R,hc,hr,est⟩ := kernel_short_all.{0} hL
  refine ⟨C,R,hc,hr,?_⟩
  intro Ω m P pr F rc ic μ X u K sol t ht J hJ w
  obtain ⟨hK,ad,law⟩ := original_law sol
  have mx : Measurable (X t.toNNReal) := ad.measurable
  have he := est t ht μ J w
  rw [← SHEUnified.ZoomAccess.actual_same.{v,0} hK hL, ← law,
    map_measureReal_apply mx (measurable_occupied hJ.measurableSet)] at he
  exact he

end SHEUnified.Group19
end

#check @SHEUnified.Group19.shortWidth
#print axioms SHEUnified.Group19.shortWidth
#check @SHEUnified.Group19.enlarge
#print axioms SHEUnified.Group19.enlarge
#check @SHEUnified.Group19.shortBound
#print axioms SHEUnified.Group19.shortBound
#check @SHEUnified.Group19.charge_nonneg
#print axioms SHEUnified.Group19.charge_nonneg
#check @SHEUnified.Group19.short_hull
#print axioms SHEUnified.Group19.short_hull
#check @SHEUnified.Group19.short_image
#print axioms SHEUnified.Group19.short_image
#check @SHEUnified.Group19.kernel_short_all
#print axioms SHEUnified.Group19.kernel_short_all
#check @SHEUnified.Group19.original_law
#print axioms SHEUnified.Group19.original_law
#check @SHEUnified.Group19.interval_power_survival
#print axioms SHEUnified.Group19.interval_power_survival
#check @Unified.Theory03.power_unit_survival
#print axioms Unified.Theory03.power_unit_survival
#check @Unified.Theory03.power_cell_event
#print axioms Unified.Theory03.power_cell_event
#check @Unified.Theory03.power_charge
#print axioms Unified.Theory03.power_charge
#check @Unified.Theory03.Forward.gapPair_indicator
#print axioms Unified.Theory03.Forward.gapPair_indicator
#check @SHEUnified.ZoomAccess.actual_same
#print axioms SHEUnified.ZoomAccess.actual_same
