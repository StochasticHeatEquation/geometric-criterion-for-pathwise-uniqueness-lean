import DS5ActualFamily

/-! A transformation defined only on a full-measure space of configurations.
    Causality is required in the trace sigma algebras, without any causal
    extension hypothesis on the rest of the space of measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.Edited
open Unified.Couple (augment)
open scoped NNReal ENNReal Classical
namespace DS5.Trace
set_option maxHeartbeats 1300000
variable {a : Index} {S : Set Input} {T : S → S}

def extend (T : S → S) (x : Input) : Input :=
  if hx : x ∈ S then (T ⟨x,hx⟩).val else x

abbrev On (S : Set Input) (m : MeasurableSpace Input) :=
  m.comap (Subtype.val : S → Input)

/-- Bounded pushforward density written directly on all measurable tests.
    This uses the original law, without treating the ambient extension as
    a globally measurable map. -/
def Bound (a : Index) (T : S → S) : Prop :=
  ∃ M : ℝ≥0, ∀ B : Set Input, MeasurableSet B →
    law a (extend T ⁻¹' B) ≤ (M:ℝ≥0∞) * law a B

def Assumptions (a : Index) (T : S → S) : Prop :=
  (∀ᵐ x ∂law a, x ∈ S) ∧ Measurable T ∧
  (∀ t, Measurable[On S (rawCounts t),On S (rawCounts t)] T) ∧ Bound a T

theorem preimage (full : ∀ᵐ x ∂law a, x ∈ S)
    {m₁ m₂ : MeasurableSpace Input} (ht : Measurable[On S m₁,On S m₂] T)
    {B : Set Input} (hb : MeasurableSet[m₂] B) :
    ∃ A, MeasurableSet[m₁] A ∧ extend T ⁻¹' B =ᵐ[law a] A := by
  obtain ⟨A,ha,e⟩ := ht (show MeasurableSet[On S m₂] (Subtype.val ⁻¹' B) from ⟨B,hb,rfl⟩)
  refine ⟨A,ha,?_⟩
  filter_upwards [full] with x hx
  have he := Set.ext_iff.mp e (⟨x,hx⟩ : S)
  simp only [mem_preimage,extend,dite_eq_left hx]
  exact he.symm

theorem preimage_null (bound : Bound a T) {B : Set Input} (hb : law a B = 0) :
    law a (extend T ⁻¹' B) = 0 := by
  obtain ⟨M,hM⟩ := bound
  apply measure_mono_null (Set.preimage_mono (f:=extend T) (subset_toMeasurable (law a) B))
  exact nonpos_iff_eq_zero.mp ((hM _ (measurableSet_toMeasurable (law a) B)).trans
    (by simp [measure_toMeasurable,hb]))

theorem map_ae (bound : Bound a T) {B C : Set Input} (e : B =ᵐ[law a] C) :
    extend T ⁻¹' B =ᵐ[law a] extend T ⁻¹' C :=
  measure_symmDiff_eq_zero_iff.mp (preimage_null bound (measure_symmDiff_eq_zero_iff.mpr e))

theorem meas (h : Assumptions a T) : Measurable (lift a (extend T)) := by
  intro D hd
  obtain ⟨B,hB,e⟩ := hd
  obtain ⟨A,hA,hx⟩ := preimage h.1 (m₁:=inferInstance) (m₂:=inferInstance) h.2.1 hB
  exact ⟨A,hA,(map_ae h.2.2.2 e).trans hx⟩

theorem qmp (h : Assumptions a T) :
    QuasiMeasurePreserving (lift a (extend T)) (probLaw a) (probLaw a) := by
  refine ⟨(meas h).aemeasurable,?_⟩
  intro B hb
  rw [Measure.map_apply (meas h) (measurableSet_of_null hb)]
  exact preimage_null h.2.2.2 hb

theorem causal (h : Assumptions a T) (t : ℝ≥0) :
    Measurable[F a t,F a t] (lift a (extend T)) := by
  have hf := canonical a
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map,hf t,MeasurableSpace.map_iInf]
  apply le_iInf
  intro s A hA
  have hA' := (iInf_le (fun r : Ioi t => augment (probLaw a) (counts (driver a) r.val)) s) A hA
  obtain ⟨B,hB,e⟩ := hA'
  have he := (qmp h).preimage_ae_eq e
  rw [rawCounts_eq] at hB ⊢
  obtain ⟨L,hL,rfl⟩ := hB
  obtain ⟨R,hR,hx⟩ := preimage h.1 (h.2.2.1 s.val) hL
  refine ⟨(N a) ⁻¹' R,⟨R,hR,rfl⟩,he.trans ?_⟩
  exact hx

#print axioms preimage
#print axioms preimage_null
#print axioms map_ae
#print axioms meas
#print axioms qmp
#print axioms causal
end DS5.Trace
