import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section
namespace G23
open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- Extended continuous mapping. Closed inverse images are enlarged by
    closed tail unions before applying Portmanteau. No joint coupling needed. -/
theorem varying_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (law : Tendsto ν atTop (𝓝 μ))
    (f : ℕ → X → Y) (g : X → Y)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (along : ∀ x, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 (μ.map g)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  let D : ℕ → Set X := fun k => closure {x | ∃ n ≥ k, f n x ∈ C}
  have closed (k) : IsClosed (D k) := isClosed_closure
  have anti : Antitone D := by
    intro k l hkl
    apply closure_mono
    rintro x ⟨n,hn,hnx⟩
    exact ⟨n,hkl.trans hn,hnx⟩
  have incl : (⋂ k, D k) ⊆ g ⁻¹' C := by
    intro x hx
    by_contra out
    have avoid : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 x, f a.1 a.2 ∈ Cᶜ :=
      (along x).eventually (hC.isOpen_compl.eventually_mem out)
    obtain ⟨p,hp,q,hq,ok⟩ := eventually_prod_iff.mp avoid
    obtain ⟨k,hk⟩ := eventually_atTop.1 hp
    obtain ⟨y,hy,n,hn,hit⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx k) {z | q z} hq
    exact ok (hk n hn) hy hit
  rw [ProbabilityMeasure.map_apply' μ hg.aemeasurable hC.measurableSet]
  refine le_trans (b := (μ : Measure X) (⋂ k, D k)) ?_ (measure_mono incl)
  rw [anti.measure_iInter (fun k => (closed k).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  refine le_iInf fun k => le_trans ?_
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law (closed k))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [ProbabilityMeasure.map_apply' (ν n) (hf n).aemeasurable hC.measurableSet]
  exact measure_mono (fun x hx => subset_closure ⟨n,hn,hx⟩)

#print axioms varying_map
end G23
