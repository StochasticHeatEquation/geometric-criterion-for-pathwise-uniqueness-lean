import Unified.PoissonCount
import Unified.PoissonMartingale
import Unified.PoissonJump
import Mathlib.Topology.Order.Cadlag

/-! Finite-window compensation on the original sample space. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable

def raw (a : Index) (N : Measure Point) (g : Point → ℝ) (t : ℝ≥0) :=
  (∫ q in {q : Point | q.1 ≤ t}, g q ∂N) -
  ∫ q in {q : Point | q.1 ≤ t}, g q ∂intensity a

variable {a : Index} {N : Measure Point} {f : Point → ℝ}

theorem cadlag_cumulative (hi : Integrable f N) :
    IsCadlag (fun t ↦ ∫ q in {q : Point | q.1 ≤ t}, f q ∂N) := by
  constructor
  · intro t
    let G := fun r : ℝ≥0 ↦ {q : Point | q.1 ≤ r}.indicator f
    have hm (r : ℝ≥0) : MeasurableSet {q : Point | q.1 ≤ r} :=
      measurableSet_le measurable_fst measurable_const
    have he : Tendsto (fun r ↦ ∫ q, G r q ∂N) (𝓝[>] t) (𝓝 (∫ q, G t q ∂N)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖f q‖)
        (.of_forall fun r ↦ (hi.indicator (hm r)).aestronglyMeasurable)
        (.of_forall fun r ↦ ae_of_all _ fun q ↦ ?_) hi.norm ?_
      · by_cases h : q.1 ≤ r <;> simp [G,h]
      · filter_upwards with q
        apply tendsto_const_nhds.congr'
        by_cases h : q.1 ≤ t
        · filter_upwards [self_mem_nhdsWithin] with r hr
          simp [G,h,h.trans (show t < r from hr).le]
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with r hr
          simp [G,h,not_le.mpr (show r < q.1 from hr)]
    simpa only [ContinuousWithinAt,G, integral_indicator (hm _)] using he
  · intro t
    refine ⟨∫ q in {q : Point | q.1 < t}, f q ∂N, ?_⟩
    simpa only [univ_inter] using integral_before (hi.integrableOn (s := univ)) t

theorem raw_cadlag_of_integrable (hi : Integrable f N) (hj : Integrable f (intensity a)) :
    IsCadlag (raw a N f) := (cadlag_cumulative hi).sub (cadlag_cumulative hj)

namespace MarkedPRM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (A : Window a)
    {g : Ω × Point → ℝ} (h : MarkedPredictable F g) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)

include h hB hS

theorem finite_memLp : MemLp g 2 (P.prod (intensity a)) := by
  have hf : (P.prod (intensity a)) (univ ×ˢ A.carrier) ≠ ∞ :=
    CountProof.product_fin A Subset.rfl
  have hm : MeasurableSet ((univ : Set Ω) ×ˢ A.carrier) := MeasurableSet.univ.prod A.measurable
  refine (memLp_indicator_const 2 hm.nullMeasurableSet B (.inr hf)).mono'
    h.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z.2 ∈ A.carrier
  · simpa [hz] using hB z
  · simp [hz,hS z hz]

theorem finite_section (ω : Ω) (hN : N A.carrier ≠ ∞) :
    Integrable (fun q ↦ g (ω,q)) N := by
  have hm : Measurable (fun q ↦ g (ω,q)) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (A.carrier.indicator (fun _ ↦ B)) N :=
    (integrable_indicator_iff A.measurable).mpr (integrableOn_const hN)
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  by_cases hq : q ∈ A.carrier
  · simpa [hq] using hB (ω,q)
  · simp [hq,hS (ω,q) hq]

theorem raw_cadlag :
    ∀ᵐ ω ∂P, IsCadlag (raw a (D.N ω) (fun q ↦ g (ω,q))) := by
  filter_upwards [CountProof.N_fin D A] with ω hn
  exact raw_cadlag_of_integrable (finite_section A h hB hS ω hn)
    (finite_section A h hB hS ω A.finite)

theorem raw_sub (A' : Window a) {g' : Ω × Point → ℝ} (h' : MarkedPredictable F g')
    {B' : ℝ} (hB' : ∀ z, ‖g' z‖ ≤ B') (hS' : ∀ z, z.2 ∉ A'.carrier → g' z = 0) :
    ∀ᵐ ω ∂P, ∀ t, raw a (D.N ω) (fun q ↦ g (ω,q) - g' (ω,q)) t =
      raw a (D.N ω) (fun q ↦ g (ω,q)) t - raw a (D.N ω) (fun q ↦ g' (ω,q)) t := by
  filter_upwards [CountProof.N_fin D A,CountProof.N_fin D A'] with ω hn hn' t
  unfold raw
  rw [integral_sub (finite_section A h hB hS ω hn).integrableOn
      (finite_section A' h' hB' hS' ω hn').integrableOn,
    integral_sub (finite_section A h hB hS ω A.finite).integrableOn
      (finite_section A' h' hB' hS' ω A'.finite).integrableOn]
  ring

end MarkedPRM
end Unified.Stable
