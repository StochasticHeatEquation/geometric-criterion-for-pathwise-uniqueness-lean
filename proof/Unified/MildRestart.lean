import Unified.BridgeRestart

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω}

def later (τ : Ω → ℝ≥0) : Set (Ω × Point) := {z | τ z.1 < z.2.1}

theorem MarkedPredictable.later_part (h : MarkedPredictable F g) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    MarkedPredictable F ((later τ).indicator g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have he : {p : ℝ≥0 × Ω | τ p.2 < p.1} = (Ioi (0:ℝ≥0) ×ˢ univ) \
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ ↑(τ p.2)} := by
    ext p
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_prod,mem_univ,and_true,mem_Ioi,WithTop.coe_le_coe]
    have : 0 ≤ τ p.2 := bot_le
    grind
  have hm : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 < p.1} := he.symm ▸
    (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) MeasurableSet.univ).diff
      (SheTheorem.predictable_stochasticInterval hτ)
  exact Measurable.indicator h (measurable_fst (β := ℝ × ℝ) hm)

theorem LocalCost.after_stop (hg : LocalCost a P g) (τ : Ω → ℝ≥0) :
    LocalCost a P ((later τ).indicator g) := by
  intro T
  filter_upwards [hg T] with ω hw
  unfold spent at *
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : (ω,p) ∈ later τ <;> simp [hp]

omit m in
private theorem section_after_stop {M : Measure Point} {ω : Ω}
    (hi : Integrable (fun p ↦ g (ω,p)) M) (t : ℝ≥0) (τ : Ω → ℝ≥0) :
    (∫ p in {q : Point | q.1 ≤ t}, (later τ).indicator g (ω,p) ∂M) =
      (∫ p in {q : Point | q.1 ≤ t}, g (ω,p) ∂M) -
      ∫ p in {q : Point | q.1 ≤ min (τ ω) t}, g (ω,p) ∂M := by
  have he : (fun p ↦ (later τ).indicator g (ω,p)) =
      {q : Point | τ ω < q.1}.indicator (fun p ↦ g (ω,p)) := by
    ext p
    by_cases h : τ ω < p.1 <;> simp [later,indicator,h]
  have hm : MeasurableSet {q : Point | τ ω < q.1} := measurableSet_lt measurable_const measurable_fst
  have hm' : MeasurableSet {q : Point | q.1 ≤ min (τ ω) t} :=
    measurableSet_le measurable_fst measurable_const
  have hs : {q : Point | q.1 ≤ min (τ ω) t} ⊆ {q : Point | q.1 ≤ t} :=
    fun p h ↦ (show p.1 ≤ min (τ ω) t from h).trans (min_le_right (τ ω) t)
  rw [he, integral_indicator hm, Measure.restrict_restrict hm,
    ← setIntegral_sdiff hm' hi.integrableOn hs]
  congr 2
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, le_min_iff]
  grind

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}

theorem MarkedPRM.value_after_stop (D : MarkedPRM a P F) (h : SimpleWindow a F g) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, D.value ((later τ).indicator g) t ω =
      D.value g t ω - D.value g (min (τ ω) t) ω := by
  obtain ⟨_,hb⟩ := h.bounded
  obtain ⟨A,hs⟩ := h.support
  filter_upwards [CountProof.N_fin D A] with ω hn t
  unfold value raw
  rw [section_after_stop (MarkedPRM.finite_section A h.pred hb hs ω hn),
    section_after_stop (MarkedPRM.finite_section A h.pred hb hs ω A.finite)]
  exact sub_sub_sub_comm ..

theorem IsIntegral.after_stop (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I)
    (h : MarkedPredictable F g) (τ : Ω → ℝ≥0) :
    IsIntegral D (fun ω p ↦ (later τ).indicator g (ω,p))
      (fun t ω ↦ I t ω - I (min (τ ω) t) ω) := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical h a
  have he (n : ℕ) : trunc (exhaustion a) Nat.cast ((later τ).indicator g) n =
      (later τ).indicator (u n) := by
    ext z
    by_cases hz : z ∈ later τ <;>
      simp [u,trunc,indicator,hz]
  apply (D.canonical_iff ((later τ).indicator g) _).mp
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((D.canonical_iff g I).mpr hi T (ε/2) (half_pos hε)) (fun _ ↦ bot_le) ?_
  intro n
  simp only [he]
  apply measure_mono_ae
  filter_upwards [D.value_after_stop (hu.finite n) τ] with ω hw
  rintro ⟨t,ht,ht'⟩
  rw [hw t, sub_sub_sub_comm] at ht'
  by_cases hx : ε / 2 < |D.value (u n) t ω - I t ω|
  · exact ⟨t,ht,hx⟩
  refine ⟨min (τ ω) t, (min_le_right ..).trans ht, ?_⟩
  change ε / 2 < |D.value (u n) (min (τ ω) t) ω - I (min (τ ω) t) ω|
  linarith [ht'.trans_le (abs_sub _ _)]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Compensated.after_stop (hi : Compensated D g I) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Compensated D ((later τ).indicator g) (fun t ω ↦ I t ω - I (min (τ ω) t) ω) :=
  (IsIntegral.after_stop hi.isIntegral hi.predictable τ).compensated
    (hi.predictable.later_part hτ) (hi.localCost.after_stop τ)

open Unified.Gaussian Unified.Clock
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem LocalSolution.restart_stop (h : LocalSolution D γ μ X u) (f : ℝ → ℝ) (hf : IsTest f)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∃ J, Compensated D ((later τ).indicator (fun z ↦ markField γ u f z.1 z.2)) J ∧
      (∀ ω, ∀ t ≤ τ ω, J t ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t →
      IntegrableOn (drift X f ω) (Ioc (τ ω : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X (τ ω) ω) f +
        (1/2 : ℝ) * (∫ r in Ioc (τ ω : ℝ) (t : ℝ), drift X f ω r) + J t ω := by
  obtain ⟨I,hi,he⟩ := h.increments f hf
  refine ⟨_,hi.after_stop hτ,fun ω t ht ↦ by simp [min_eq_right ht],?_⟩
  filter_upwards [he] with ω hw t ht
  simpa only [min_eq_left ht] using hw (τ ω) t ht

end Unified.Stable
