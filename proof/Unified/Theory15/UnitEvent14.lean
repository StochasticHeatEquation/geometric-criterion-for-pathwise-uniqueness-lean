import Unified.Theory15.UnitProcess14
import Actual.Local

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}


def onEvent (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  Tail.mask G (Tail.window 0 1 H)

theorem event_pred (hp : Tail.Pred F H) (hG : MeasurableSet[F 0] G) :
    Tail.Pred F (onEvent G H) := hp.mask_window hG 1

omit m in
theorem event_input (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    input (onEvent G H) = Tail.mask G (Tail.window 0 1 (input H)) := by
  funext s ω y
  by_cases h : ω ∈ G <;> by_cases t : s ∈ Ioc (0:ℝ≥0) 1 <;>
    simp [input,onEvent,Tail.mask,Tail.window,h,t,indicator]

omit m in
theorem event_base (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    base (onEvent G H) ω =ᵐ[unitBox] G.indicator (base H) ω := by
  rw [← Q_box]
  filter_upwards [ae_restrict_mem (measurable_region 0 1)] with z hz
  have ht : z.1.toNNReal ∈ Ioc (0:ℝ≥0) 1 := by
    refine ⟨Real.toNNReal_pos.mpr ?_,Real.toNNReal_le_iff_le_coe.mpr hz.1.2.le⟩
    simpa using hz.1.1
  by_cases h : ω ∈ G
  · simp only [base,onEvent,Tail.mask,Tail.window,indicator_of_mem h,if_pos ht]
  · simp only [base,onEvent,Tail.mask,indicator_of_notMem h,mul_zero]
    <;> rfl

omit m in
theorem event_charge (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) (a : ℝ) :
    charge a (onEvent G H) = G.indicator (charge a H) := by
  funext ω
  have he : (decay • base (onEvent G H) ω : ℝ × ℝ → ℝ) =ᵐ[unitBox]
      decay • G.indicator (base H) ω := by
    filter_upwards [event_base G H ω] with z hz
    change decay z * base (onEvent G H) ω z = decay z * G.indicator (base H) ω z
    rw [hz]
  rw [charge,eLpNorm_congr_ae he]
  by_cases h : ω ∈ G
  · rw [indicator_of_mem h,indicator_of_mem h]
    <;> rfl
  · simp [indicator_of_notMem h]

omit m in
theorem event_two (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    two (onEvent G H) = G.indicator (two H) := by
  funext ω
  rw [two,eLpNorm_congr_ae (event_base G H ω)]
  by_cases h : ω ∈ G
  · rw [indicator_of_mem h,indicator_of_mem h]
    <;> rfl
  · simp [indicator_of_notMem h]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {M N : ℝ≥0 → Ω → V}


open Unified.Local16.ClockRoot (Driver)

variable {d : Driver P F a} {U U' : ℝ≥0 → Ω → ℝ → V}


theorem jump_event
    (j : Tail.Jump (AfterCut.basis 0 1) D U 0 1 univ M)
    (k : Tail.Jump (AfterCut.basis 0 1) D (Tail.mask G (Tail.window 0 1 U)) 0 1 univ N) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = G.indicator (M t) ω := by
  let B := AfterCut.basis 0 1
  have hc (i : AfterCut.indices 0 1) : ∀ᵐ ω ∂P, ∀ t,
      Inner.inner ℝ (B i) (N t ω) = Inner.inner ℝ (B i) (G.indicator (M t) ω) := by
    have hi := (k.2.2 i).isIntegral
    have hj := (j.2.2 i).isIntegral
    have hz := (Stable.Compensated.zero D).isIntegral
    filter_upwards [SHEClosed.Actual.jump_local hi hj,SHEClosed.Actual.jump_local hi hz]
      with ω ha hb t
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h]
      refine ha ?_ t
      funext p
      by_cases ht : p ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc 0 1
      · simp only [Stable.markedSlice,indicator_of_mem ht,Tail.component,Tail.mask,
          indicator_of_mem h,Tail.window,if_pos (show p.1 ∈ Ioc 0 1 from ht.2)]
      · simp only [Stable.markedSlice,indicator_of_notMem ht]
    · rw [indicator_of_notMem h,inner_zero_right]
      refine hb ?_ t
      funext p
      simp [Stable.markedSlice,Tail.component,Tail.mask,indicator,h]
  filter_upwards [ae_all_iff.mpr hc] with ω hw t
  apply B.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i t]

theorem Realizes.event (hG : MeasurableSet[F 0] G) (j : Realizes d (input H) M)
    (k : Realizes d (input (onEvent G H)) N) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = G.indicator (M t) ω := by
  rw [event_input] at k
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    obtain ⟨_,_,k⟩ := k
    filter_upwards [j.masked_increments hG k,j.zero] with ω hw hz t
    rw [hw]
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h,indicator_of_mem h,hz _ (min_le_left _ _),sub_zero]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  | @marked δ D => exact jump_event (D:=D) (U:=input H) j k


end Unified.Theory15.UnitNoise14
