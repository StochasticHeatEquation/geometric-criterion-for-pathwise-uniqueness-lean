import Unified.Theory14.SiteEvents

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Finset ℤ} {T : ℝ≥0} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {b : ℝ}

def threshold (L : Model D) (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0 × Ω → ℤ → ℝ)
    (i : ℤ) (x : ℝ≥0 × Ω) :=
  L.l * L.e i * ((if 0 < x.1 ∧ (x.1 : WithTop ℝ≥0) ≤ τ x.2 then u x else 0) i) ^ L.α

/-- At each site the same measurable list represents the arrivals, count
and jump mass. The time map is injective on the joint tagged support. -/
theorem layer (H : SitePRM P L T N) (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0 × Ω → ℤ → ℝ)
    (hq : ∀ i ∈ D, Measurable[F.predictable] (threshold L τ u i))
    (hb : ∀ i ∈ D, ∀ x, threshold L τ u i x ≤ b) :
    ∃ W : ↥D → Ω → List Point, (∀ i, Measurable (W i)) ∧
    ∀ᵐ ω ∂P, InjOn time (points D N ω) ∧
      ∀ i : ↥D, Ordered (W i ω) ∧
        (∀ p, p ∈ W i ω ↔ (i.val,p) ∈ arrivals L N τ u ω) ∧
        N i.val ω (accept (threshold L τ u i.val) ω) = ((W i ω).length : ℝ≥0∞) ∧
        (rawJump (N i.val) (threshold L τ u i.val) ω).toReal / L.l =
          ((W i ω).map (fun p => p.2.1)).sum / L.l := by
  refine ⟨fun i => acceptedList (N i.val) b (threshold L τ u i.val),
    fun i => accepted_meas H i b (hq i i.property),?_⟩
  filter_upwards [H.time_simple,ae_all_iff.mpr fun i : ↥D => accepted_records H i
      (hb i i.property),ae_all_iff.mpr fun i : ↥D => jump_eq H i (hq i i.property)
      (hb i i.property)] with ω ht hr hj
  refine ⟨ht,fun i => ⟨(hr i).ordered,?_,(hr i).mass,congrArg (· / L.l) (hj i)⟩⟩
  intro p
  rw [(hr i).mem]
  simp only [accept,arrivals,threshold,mem_ofPred_eq,i.property,true_and]
  tauto

end Unified.Theory14.Events
