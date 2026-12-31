import Unified.BridgeSolution

/-! Deterministic restart on the original time axis, with unchanged driving
measure and filtration. The cutoff excludes the possible jump at the restart. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω}

theorem LocalCost.after (hg : LocalCost a P g) (s : ℝ≥0) :
    LocalCost a P ((futureSet s univ).indicator g) := by
  intro T
  filter_upwards [hg T] with ω hw
  unfold spent at *
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : (ω,p) ∈ futureSet s (univ : Set Ω) <;> simp [hp]

omit m in
private theorem section_after {M : Measure Point} {ω : Ω}
    (hi : Integrable (fun p ↦ g (ω,p)) M) (s t : ℝ≥0) :
    (∫ p in {q : Point | q.1 ≤ t}, (futureSet s univ).indicator g (ω,p) ∂M) =
      (∫ p in {q : Point | q.1 ≤ t}, g (ω,p) ∂M) -
      ∫ p in {q : Point | q.1 ≤ min s t}, g (ω,p) ∂M := by
  have he : (fun p ↦ (futureSet s univ).indicator g (ω,p)) =
      {q : Point | s < q.1}.indicator (fun p ↦ g (ω,p)) := by
    ext p
    simp [futureSet,indicator]
  have hm : MeasurableSet {q : Point | s < q.1} := measurableSet_lt measurable_const measurable_fst
  have hm' : MeasurableSet {q : Point | q.1 ≤ min s t} :=
    measurableSet_le measurable_fst measurable_const
  have hs : {q : Point | q.1 ≤ min s t} ⊆ {q : Point | q.1 ≤ t} :=
    fun p h ↦ (show p.1 ≤ min s t from h).trans (min_le_right s t)
  rw [he, integral_indicator hm, Measure.restrict_restrict hm,
    ← setIntegral_sdiff hm' hi.integrableOn hs]
  congr 2
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, le_min_iff]
  grind

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}

theorem MarkedPRM.value_after (D : MarkedPRM a P F) (h : SimpleWindow a F g) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, D.value ((futureSet s univ).indicator g) t ω =
      D.value g t ω - D.value g (min s t) ω := by
  obtain ⟨_,hb⟩ := h.bounded
  obtain ⟨A,hs⟩ := h.support
  filter_upwards [CountProof.N_fin D A] with ω hn t
  unfold value raw
  rw [section_after (MarkedPRM.finite_section A h.pred hb hs ω hn),
    section_after (MarkedPRM.finite_section A h.pred hb hs ω A.finite)]
  exact sub_sub_sub_comm ..

theorem IsIntegral.after (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I)
    (h : MarkedPredictable F g) (s : ℝ≥0) :
    IsIntegral D (fun ω p ↦ (futureSet s univ).indicator g (ω,p))
      (fun t ω ↦ I t ω - I (min s t) ω) := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical h a
  have he (n : ℕ) : trunc (exhaustion a) Nat.cast ((futureSet s univ).indicator g) n =
      (futureSet s univ).indicator (u n) := by
    ext z
    by_cases hz : z ∈ futureSet s (univ : Set Ω) <;>
      simp [u,trunc,indicator,hz]
  apply (D.canonical_iff ((futureSet s univ).indicator g) _).mp
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((D.canonical_iff g I).mpr hi T (ε/2) (half_pos hε)) (fun _ ↦ bot_le) ?_
  intro n
  simp only [he]
  apply measure_mono_ae
  filter_upwards [D.value_after (hu.finite n) s] with ω hw
  rintro ⟨t,ht,ht'⟩
  rw [hw t, sub_sub_sub_comm] at ht'
  by_cases hx : ε / 2 < |D.value (u n) t ω - I t ω|
  · exact ⟨t,ht,hx⟩
  refine ⟨min s t, (min_le_right ..).trans ht, ?_⟩
  change ε / 2 < |D.value (u n) (min s t) ω - I (min s t) ω|
  linarith [ht'.trans_le (abs_sub _ _)]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Compensated.after (hi : Compensated D g I) (s : ℝ≥0) :
    Compensated D ((futureSet s univ).indicator g) (fun t ω ↦ I t ω - I (min s t) ω) :=
  (IsIntegral.after hi.isIntegral hi.predictable s).compensated
    (hi.predictable.futureSet MeasurableSet.univ) (hi.localCost.after s)

open Unified.Gaussian Unified.Clock
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem LocalSolution.restart (h : LocalSolution D γ μ X u) (f : ℝ → ℝ) (hf : IsTest f)
    (s : ℝ≥0) :
    ∃ J, Compensated D ((futureSet s univ).indicator (fun z ↦ markField γ u f z.1 z.2)) J ∧
      (∀ t ≤ s, ∀ ω, J t ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s ≤ t →
      IntegrableOn (drift X f ω) (Ioc (s : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X s ω) f +
        (1/2 : ℝ) * (∫ r in Ioc (s : ℝ) (t : ℝ), drift X f ω r) + J t ω := by
  obtain ⟨I,hi,he⟩ := h.increments f hf
  refine ⟨_,hi.after s,fun t ht ω ↦ by simp [min_eq_right ht],?_⟩
  filter_upwards [he] with ω hw t ht
  simpa only [min_eq_left ht] using hw s t ht

end Unified.Stable
