import Unified.Local16.WeakCutWhite
import Unified.Local16.WeakCutJump
import Unified.Local16.MassBias

/-! Actual supremum tail of the nonnegative difference mass. It has a
countably observed representative at every deterministic cut, including
the terminal cut. No extra path regularity outside the original full
probability set is imposed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Couple
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {r T : ℝ≥0} {K : ℝ}

def massExceeds (X Y : Paths.Process Ω) (r T : ℝ≥0) (K : ℝ) : Set Ω :=
  {w | ∃ t ∈ Icc r T, K < massDifference X Y w t}

theorem massDifference_adapted (hx : Adapted F X) (hy : Adapted F Y) :
    ∀ t, Measurable[F t] (fun w => massDifference X Y w t) := by
  intro t
  exact (Clock.measurable_mass.comp (hx t)).sub (Clock.measurable_mass.comp (hy t))

theorem massDifference_nonneg (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ massDifference X Y w t := by
  filter_upwards [ratio_nonneg ho (d := 1) zero_lt_one] with w hw
  simpa only [ratio,div_one] using hw

theorem massDifference_cadlag (hx : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (hy : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) :
    ∀ᵐ w ∂P, IsCadlag (massDifference X Y w) := by
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  filter_upwards [hx,hy] with w h k
  exact (h.continuous_comp hm).sub (k.continuous_comp hm)

theorem massExceeds_countable (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w)) (hr : r ≤ T) :
    ∃ E : Set Ω, MeasurableSet[F T] E ∧
      ∀ᵐ w ∂P, w ∈ massExceeds X Y r T K ↔ w ∈ E := by
  classical
  obtain ⟨D,hd,den⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let U := insert T (D ∩ Icc r T)
  have hU : U.Countable := (hd.mono inter_subset_left).insert T
  letI : Countable U := hU.to_subtype
  let E : Set Ω := ⋃ t : U, {w | K < massDifference X Y w t}
  have sub (t : U) : t.val ∈ Icc r T := by
    rcases (show t.val = T ∨ t.val ∈ D ∩ Icc r T from t.property) with h|h
    · rw [h]; exact right_mem_Icc.mpr hr
    · exact h.2
  have em : MeasurableSet[F T] E :=
    MeasurableSet.iUnion fun t : U => measurableSet_lt measurable_const
      ((ad t).mono (F.mono (sub t).2) le_rfl)
  refine ⟨E,em,?_⟩
  filter_upwards [cad] with w hw
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨v,hv,hz⟩ : ∃ v ∈ U, K < massDifference X Y w v := by
      rcases ht.2.eq_or_lt with eq | lt
      · exact ⟨T,mem_insert ..,eq ▸ h⟩
      obtain ⟨d,hd',hd''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((hw.isRightContinuous t).eventually (lt_mem_nhds h))
      obtain ⟨p,hp,hp₁,hp₂⟩ := den.exists_between (lt_min hd' lt)
      exact ⟨p,Or.inr ⟨hp,ht.1.trans hp₁.le,(lt_min_iff.mp hp₂).2.le⟩,
        hd'' ⟨hp₁,(lt_min_iff.mp hp₂).1⟩⟩
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,hz⟩
  · intro h
    obtain ⟨t,ht⟩ := mem_iUnion.mp h
    exact ⟨t.val,sub t,ht⟩

end Unified.Local16
#print axioms Unified.Local16.massExceeds_countable
