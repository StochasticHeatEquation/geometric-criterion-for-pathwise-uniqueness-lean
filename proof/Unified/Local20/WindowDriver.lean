import Unified.Local20.WindowIntensity
import Unified.Local20.WindowStop

/-! Unit-slab driver built path by path by shifting and rescaling D.N. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Unified.Stable ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
variable {a : Index}

theorem intensity_preimage (hh : 0 < h) (x : ℝ) {A : Set Point} (hA : MeasurableSet A) :
    intensity a (rescale a h x ⁻¹' A) = intensity a A := by
  rw [← Measure.map_apply (rescale_meas _ _ _) hA,intensity_map a hh]

def pull (hh : 0 < h) (x : ℝ) (A : Stable.Window a) : Stable.Window a where
  carrier := rescale a h x ⁻¹' A.carrier
  measurable := rescale_meas _ _ _ A.measurable
  finite := by rw [intensity_preimage hh x A.measurable]; exact A.finite

variable [IsProbabilityMeasure P]
def scaledPRM (D : MarkedPRM a P F) (hh : 0 < h) (x : ℝ) :
    MarkedPRM a P (speed F hh) where
  N ω := (D.N ω).map (rescale a h x)
  eval A hA := by
    simp only [Measure.map_apply (rescale_meas _ _ _) hA]
    exact D.eval _ (rescale_meas _ _ _ hA)
  count A := D.count (pull hh x A)
  measurable A := D.measurable _
  version A := by
    simp only [Measure.map_apply (rescale_meas _ _ _) A.measurable]
    exact D.version (pull hh x A)
  law A := by
    rw [D.law]
    simp only [pull,intensity_preimage hh x A.measurable]
  disjoint n A hd := D.disjoint n (fun i => pull hh x (A i))
    (fun _ _ hij => (hd hij).preimage _)
  past s A hs := by
    apply D.past (h * s)
    intro p hp
    have hy : p.1 / h ≤ s := hs _ hp
    rw [div_le_iff₀ hh,mul_comm] at hy
    exact hy
  future s := by
    refine indep_of_indep_of_le (D.future (h*s)) le_rfl (iSup_le fun A => ?_)
    have hx : ∀ p ∈ (pull hh x A.val).carrier, h*s < p.1 := by
      intro p hp
      have hy : s < p.1 / h := A.property _ hp
      rw [lt_div_iff₀ hh,mul_comm] at hy
      exact hy
    exact le_iSup (fun B : {B : Stable.Window a // ∀ p ∈ B.carrier, h*s < p.1} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨_,hx⟩

variable [F.IsComplete P] [F.IsRightContinuous]
def unitPRM (D : MarkedPRM a P F) (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) :
    MarkedPRM a P (unitF hτ hh) := scaledPRM (Shift.randomPRM D hτ) hh x

theorem unit_eval (D : MarkedPRM a P F) (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ)
    (ω : Ω) {A : Set Point} (hA : MeasurableSet A) :
    (unitPRM D hτ hh x).N ω A = D.N ω (Shift.pushed (τ ω) (rescale a h x ⁻¹' A)) := by
  change ((Shift.shiftedMeasure D (τ ω) ω).map (rescale a h x)) A = _
  rw [Measure.map_apply (rescale_meas _ _ _) hA,Shift.shiftedMeasure_eval _ _ _
    (rescale_meas _ _ _ hA)]

theorem unit_event (D : MarkedPRM a P F) (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ)
    {ω : Ω} {t : ℝ≥0} (hw : τ ω = t) :
    (unitPRM D hτ hh x).N ω =
      (unitPRM D (τ := fun _ => t) (isStoppingTime_const F t) hh x).N ω :=
  congrArg (Measure.map (rescale a h x)) (prm_event D hτ hw)

end Unified.Local20.Window

#check Unified.Local20.Window.unit_eval
#print axioms Unified.Local20.Window.scaledPRM
#print axioms Unified.Local20.Window.unitPRM
#print axioms Unified.Local20.Window.unit_event
