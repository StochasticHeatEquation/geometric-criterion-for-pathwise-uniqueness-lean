import Unified.Theory10.RingContent

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {S : ℝ≥0} {Y ν : Ω → FiniteMeasure ℝ}

def oneSet (s : Set ℝ) := s.indicator (1 : ℝ → ℝ)

theorem ring_pi : IsPiSystem ringSets := fun _ hs _ ht _ => ring_alg.inter_mem hs ht

theorem ring_random (h : ∀ s ∈ ringSets, Measurable[F S] fun ω => (Y ω).toMeasure s) :
    Measurable[F S] Y := by
  let : MeasurableSpace Ω := F S
  have hμ : Measurable (fun ω => (Y ω).toMeasure) :=
    Measurable.measure_of_isPiSystem ring_gen ring_pi h (h _ ring_alg.univ_mem)
  exact hμ.subtype_mk

def RingData (P : Measure Ω) (ν : Ω → FiniteMeasure ℝ) (r : Set ℝ → Ω → ℝ) : Prop :=
  (∀ s ∈ ringSets, ∀ᵐ ω ∂P, 0 ≤ r s ω ∧ r s ω ≤ evaluate ν (oneSet s) ω) ∧
  ∀ s ∈ ringSets, ∀ t ∈ ringSets, Disjoint s t → r (s ∪ t) =ᵐ[P] r s + r t

theorem simultaneous_content {r : Set ℝ → Ω → ℝ} (h : RingData P ν r) :
    ∀ᵐ ω ∂P, DominatedContent (ν ω) (fun s => r s ω) := by
  have hi := ae_ball_iff ring_count |>.mpr h.1
  have ha : ∀ᵐ ω ∂P, ∀ s ∈ ringSets, ∀ t ∈ ringSets, Disjoint s t →
      r (s ∪ t) ω = r s ω + r t ω := by
    apply (ae_ball_iff ring_count).mpr
    intro s hs
    apply (ae_ball_iff ring_count).mpr
    intro t ht
    by_cases hd : Disjoint s t
    · exact (h.2 s hs t ht hd).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ h' => (hd h').elim
  filter_upwards [hi,ha] with ω hw he
  refine ⟨?_,?_,he⟩
  · have hz := he ∅ ring_alg.empty_mem ∅ ring_alg.empty_mem (by simp)
    rw [union_empty] at hz
    linarith
  intro s hs
  obtain ⟨hp,hb⟩ := hw s hs
  refine ⟨hp,?_⟩
  simp only [evaluate,pair,oneSet,integral_indicator_one (ring_meas hs)] at hb
  exact (ENNReal.ofReal_le_ofReal hb).trans ENNReal.ofReal_toReal_le

/-- No measurable choice for extensions is postulated. Ring evaluations
are measurable by completeness and generate the finite-measure space. -/
theorem ring_extension [F.IsComplete P] {r : Set ℝ → Ω → ℝ}
    (hm : ∀ s ∈ ringSets, Measurable[F S] (r s)) (h : RingData P ν r) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧
      (∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (ν ω).toMeasure) ∧
      ∀ s ∈ ringSets, evaluate Y (oneSet s) =ᵐ[P] r s := by
  classical
  let E := fun ω => DominatedContent (ν ω) (fun s => r s ω)
  let Y := fun ω => if hw : E ω then (extend_content hw).choose else 0
  have he : ∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (ν ω).toMeasure ∧
      ∀ s ∈ ringSets, (Y ω).toMeasure s = ENNReal.ofReal (r s ω) := by
    filter_upwards [simultaneous_content h] with ω hw
    dsimp only [Y]
    rw [dite_eq_left (show E ω from hw)]
    exact (extend_content hw).choose_spec
  refine ⟨Y,ring_random ?_,he.mono (fun _ hw => hw.1),?_⟩
  · intro s hs A hA
    exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm s hs).ennreal_ofReal hA)
      (he.mono fun ω hw => by simp only [mem_preimage,hw.2 s hs])
  intro s hs
  filter_upwards [he,h.1 s hs] with ω hw hn
  simp only [evaluate,pair,oneSet,integral_indicator_one (ring_meas hs),Measure.real,
    hw.2 s hs,ENNReal.toReal_ofReal hn.1]

end Unified.Theory10
