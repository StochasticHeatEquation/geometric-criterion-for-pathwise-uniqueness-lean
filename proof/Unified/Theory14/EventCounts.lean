import Unified.Theory14.EventStop

open MeasureTheory Set TopologicalSpace Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (A : Window a)

def cut (U : Tests) : Window a :=
  ⟨U.val ∩ A.carrier,(isOpen_of_mem_countableBasis U.property).measurableSet.inter A.measurable,
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)⟩

/-- Using actual natural count versions avoids completing the past sigma-field. -/
def counted (ω : Ω) : List Point :=
  decode (fun U => if D.count (cut A U) ω ≠ 0 then 1 else 0)

omit m in
theorem counted_meas {s : MeasurableSpace Ω} {f : Tests → Ω → ℕ}
    (h : ∀ U, Measurable[s] (f U)) :
    Measurable[s] (fun ω => decode (fun U => if f U ω ≠ 0 then 1 else 0)) := by
  apply decode_meas.comp
  apply measurable_pi_iff.mpr
  intro U
  exact Measurable.ite (measurableSet_eq_fun (h U) measurable_const).compl
    measurable_const measurable_const

theorem counted_eq : counted D A =ᵐ[P] fun ω => read (D.N ω) A.carrier := by
  filter_upwards [ae_all_iff.mpr (fun U => D.version (cut A U))] with ω h
  apply congrArg decode
  funext U
  have hu : D.N ω (U.val ∩ A.carrier) = (D.count (cut A U) ω : ℝ≥0∞) := h U
  simp [hu]

theorem counted_past (t : ℝ≥0) (ht : ∀ p ∈ A.carrier, p.1 ≤ t) :
    Measurable[F t] (counted D A) :=
  counted_meas (f := fun U => D.count (cut A U)) fun _ => D.past t _ fun p hp => ht p hp.2

/-- This is only the unfiltered list on a deterministic future window. -/
theorem counted_future (t : ℝ≥0) (ht : ∀ p ∈ A.carrier, t < p.1) :
    Measurable[futureCounts D.count t] (counted D A) := by
  apply counted_meas (f := fun U => D.count (cut A U))
  intro U
  apply Measurable.of_comap_le
  exact le_iSup (fun B : {B : Window a // ∀ p ∈ B.carrier, t < p.1} =>
    MeasurableSpace.comap (D.count B.val) inferInstance)
      ⟨cut A U,fun p hp => ht p hp.2⟩

end Unified.Theory14.Events
