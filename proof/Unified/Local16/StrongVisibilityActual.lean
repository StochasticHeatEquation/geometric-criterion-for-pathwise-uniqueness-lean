import Unified.Local16.StrongDescend
import Unified.Local16.StrongCausalActual

/- Every past event in the common driver comes from a past event of the
old driver modulo a null set. In particular, an extended solution given
by the old full input can be read in the old filtration at that time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance VisibilityActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

open Couple (augment whitePast jumpPast)
variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

omit [IsProbabilityMeasure Q] [F.IsRightContinuous] in
theorem reflect_adapted (hd : Reflects p Q P) {U : ℝ≥0 → MeasurableSpace Δ}
    (hle : ∀ t, U t ≤ augment Q ((F t).comap p))
    (hy : ∀ t, Measurable[U t] (Y t)) (he : ∀ᵐ z ∂Q, ∀ t, (X (p z)).val t = Y t z) :
    Adapted F (track X) := by
  intro t S hS
  obtain ⟨_,⟨B,hB,rfl⟩,hb⟩ := hle t _ (hy t hS)
  have ht : (track X t ⁻¹' S) =ᵐ[P] B := by
    refine hd (fun w => (track X t w ∈ S ↔ w ∈ B)) ?_
    filter_upwards [he,hb] with z hz hb'
    change (X (p z)).val t ∈ S ↔ _
    rw [hz t]
    exact hb'
  rw [← symmDiff_symmDiff_cancel_left B (track X t ⁻¹' S)]
  exact hB.symmDiff (Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P)
    (measure_symmDiff_eq_zero_iff.mpr ht.symm) t)

theorem null_aug (Q : Measure Δ) (U : MeasurableSpace Δ) :
    MeasurableSpace.generateFrom {S : Set Δ | (@Measure.toOuterMeasure Δ l Q) S = 0} ≤ @Couple.augment Δ l Q U := by
  letI : MeasurableSpace Δ := l
  apply MeasurableSpace.generateFrom_le
  intro S hS
  refine ⟨∅,@MeasurableSet.empty _ U,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (show Q S = 0 from hS)]
    with w hw using iff_of_false hw (notMem_empty _)

theorem white_base_adapted {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (hd : Reflects p Q P) (hn : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A)
    (y : WhitePath V b.scheme γ μ Y v) (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    Adapted F (track X) := by
  refine reflect_adapted (F:=F) hd ?_ (white_adapted (b:=b) y) he
  intro t
  refine sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) (null_aug Q _)
  intro S hS
  have hm : @Measurable Δ Ω ((F t).comap p) (F t) p := Measurable.of_comap_le le_rfl
  refine ⟨_,((W.past t A.val A.property).comp hm) hS,?_⟩
  filter_upwards [hn A.val] with z hz
  exact iff_of_eq (congrArg (· ∈ S) hz.symm)

theorem marked_base_adapted {D : Stable.MarkedPRM δ P F} {J : Stable.MarkedPRM δ Q G}
    {b : Fixed δ.val} (hd : Reflects p Q P)
    (hn : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] J.count A)
    (y : MarkedPath J b.scheme γ μ Y v) (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    Adapted F (track X) := by
  refine reflect_adapted (F:=F) hd ?_ (marked_adapted (b:=b) y) he
  intro t
  refine sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) (null_aug Q _)
  intro S hS
  have hm : @Measurable Δ Ω ((F t).comap p) (F t) p := Measurable.of_comap_le le_rfl
  refine ⟨_,((D.past t A.val A.property).comp hm) hS,?_⟩
  filter_upwards [hn A.val] with z hz
  exact iff_of_eq (congrArg (· ∈ S) hz.symm)

end Unified.Local16.Strong

#check @Unified.Local16.Strong.reflect_adapted
#print axioms Unified.Local16.Strong.reflect_adapted
#check @Unified.Local16.Strong.null_aug
#print axioms Unified.Local16.Strong.null_aug
#check @Unified.Local16.Strong.white_base_adapted
#print axioms Unified.Local16.Strong.white_base_adapted
#check @Unified.Local16.Strong.marked_base_adapted
#print axioms Unified.Local16.Strong.marked_base_adapted
