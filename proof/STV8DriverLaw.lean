import STV8Site

/-! Restriction to the actual inverse image transports outer-probability
events, including the uncountable supremum tests in IsIntegral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

variable (c : Chart P F t S D θ η)
include c

omit [IsProbabilityMeasure P] in
theorem Chart.outer (B : Set Ω) :
    P (η ⁻¹' B ∩ D) ≤ P B := by
  let A := toMeasurable P B
  have ma : MeasurableSet A := measurableSet_toMeasurable P B
  calc
    P (η ⁻¹' B ∩ D) ≤ P (η ⁻¹' A ∩ D) :=
      measure_mono (fun _ h => ⟨subset_toMeasurable P B h.1,h.2⟩)
    _ = ((P.restrict D).map η) A := by
      rw [Measure.map_apply c.back ma,Measure.restrict_apply (c.back ma)]
    _ ≤ P B := by
      rw [c.law]
      exact (Measure.restrict_le_self A).trans_eq (measure_toMeasurable B)

theorem Chart.product {E : Type*} [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    {p : Ω × E → Prop} (hp : ∀ᵐ q ∂P.prod ν, p q) :
    ∀ᵐ q ∂P.prod ν, q.1 ∈ D → p (η q.1,q.2) := by
  have md : MeasurableSet (D ×ˢ (univ : Set E)) :=
    (F.le t _ c.dst).prod MeasurableSet.univ
  have h : ∀ᵐ q ∂(P.restrict D).prod ν, p (η q.1,q.2) := by
    apply ae_of_ae_map (p:=p) (c.back.prodMap (measurable_id (α:=E))).aemeasurable
    rw [← Measure.map_prod_map _ _ c.back measurable_id,c.law,Measure.map_id]
    exact ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hp
  have eq : (P.restrict D).prod ν = (P.prod ν).restrict (D ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [eq] at h
  exact ((ae_restrict_iff' md).mp h).mono (fun _ hw hd => hw ⟨hd,mem_univ _⟩)

omit [IsProbabilityMeasure P] in
theorem Chart.predictable :
    Measurable[F.predictable,F.predictable] (Prod.map (id : ℝ≥0 → ℝ≥0) η) := by
  unfold Filtration.predictable
  refine @measurable_generateFrom _ _ F.predictable _ _ ?_
  rintro _ (⟨B,mB,rfl⟩|⟨r,B,mB,rfl⟩)
  · exact @MeasurableSpace.measurableSet_generateFrom _ _ _
      (Or.inl ⟨η ⁻¹' B,c.inverse _ mB,rfl⟩)
  · exact @MeasurableSpace.measurableSet_generateFrom _ _ _
      (Or.inr ⟨r,η ⁻¹' B,c.inverse _ mB,rfl⟩)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Chart.outer
#print axioms DS5.RealRows.Sign.Chart.product
#print axioms DS5.RealRows.Sign.Chart.predictable

