import G19TriangularMoving
import Actual.JointInput

open MeasureTheory Set Filter Unified
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

variable {E Y : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → E} {Z : Ω → E}

theorem map_probability {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {u : A → E} {f : E → Y}
    (hu : AEMeasurable u Q) (hf : Measurable f) :
    (Q.map u).toProbabilityMeasure.map f = (Q.map (f ∘ u)).toProbabilityMeasure := by
  rw! [← Measure.toProbabilityMeasure_map,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hu]
  rfl

theorem varying_law (law : TendstoInDistribution X atTop Z Pn P)
    {f : ℕ → E → Y} {g : E → Y} (hf : ∀ k, Continuous (f k)) (hg : Continuous g)
    (along : ∀ x, Tendsto (fun a : ℕ × E => f a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoInDistribution (fun n => f n ∘ X n) atTop (g ∘ Z) Pn P := by
  refine ⟨fun n => (hf n).measurable.comp_aemeasurable (law.forall_aemeasurable n),
    hg.measurable.comp_aemeasurable law.aemeasurable_limit,?_⟩
  have h := G23.varying_map law.tendsto f g (fun n => (hf n).measurable) hg.measurable along
  simp_rw [map_probability law.aemeasurable_limit hg.measurable,
    fun n => map_probability (law.forall_aemeasurable n) (hf n).measurable] at h
  exact h

namespace Range

abbrev V (r : Range) (n : ℕ) := Lp ℝ r.out (Clock.spaceTime n)

scoped instance slabMeas (r : Range) (n : ℕ) : MeasurableSpace (r.V n) := borel (r.V n)
scoped instance slabBorel (r : Range) (n : ℕ) : BorelSpace (r.V n) := ⟨rfl⟩
scoped instance slabCountable (r : Range) (n : ℕ) : SecondCountableTopology (r.V n) := by
  letI : Fact (r.out ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  letI : MeasureTheory.IsSeparable (Clock.spaceTime n) := by
    unfold Clock.spaceTime
    infer_instance
  exact Lp.SecondCountableTopology

variable (r : Range) [SecondCountableTopology E] {k : ℕ → ℕ}

/-- No convergence on a common sample space is used. The first coordinate
retains the entire observation, including both drivers, any other recorded
coordinates and any fixed Polish auxiliary variable. -/
theorem joined (n : ℕ) {π : E → Space × Space} (hc : Continuous π)
    (hk : Tendsto k atTop atTop) (law : TendstoInDistribution X atTop Z Pn P) :
    TendstoInDistribution (fun i w => (X i w,r.truncated n (k i) (π (X i w)))) atTop
      (fun w => (Z w,r.amplitude n (π (Z w)))) Pn P := by
  let f := fun i (a : E) => (a,r.truncated n (k i) (π a))
  let g := fun a : E => (a,r.amplitude n (π a))
  refine varying_law (f:=f) (g:=g) law
    (fun i => continuous_id.prodMk ((r.truncated_cont n (k i)).comp hc))
    (continuous_id.prodMk ((r.amplitude_cont n).comp hc)) ?_
  intro x
  have h1 : Tendsto (fun a : ℕ × E => k a.1) (atTop ×ˢ 𝓝 x) atTop :=
    hk.comp tendsto_fst
  have h2 : Tendsto (fun a : ℕ × E => π a.2) (atTop ×ˢ 𝓝 x) (𝓝 (π x)) :=
    (hc.tendsto x).comp tendsto_snd
  exact tendsto_snd.prodMk_nhds (r.truncated_limit n h1 h2)

variable {F : Filtration ℝ≥0 m} {x : Ω → Space × Space} {u v : Paths.Field Ω}

theorem represents_pair (n : ℕ)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (xu : represents P read (Prod.fst ∘ x) u)
    (xv : represents P read (Prod.snd ∘ x) v) :
    ∀ᵐ w ∂P, ∀ᵐ z ∂Clock.spaceTime n,
      read (x w).1 z.1.toNNReal z.2 = u z.1.toNNReal w z.2 ∧
      read (x w).2 z.1.toNNReal z.2 = v z.1.toNNReal w z.2 := by
  filter_upwards [represent_box coords xu hu n,represent_box coords xv hv n] with w a b
  filter_upwards [a,b] with z h k
  exact ⟨h,k⟩

theorem actual_pre (n k : ℕ)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (xu : represents P read (Prod.fst ∘ x) u)
    (xv : represents P read (Prod.snd ∘ x) v) :
    ∀ᵐ w ∂P, ⇑(r.truncated n k (x w)) =ᵐ[Clock.spaceTime n] fun z =>
      r.actual k z.2 (u z.1.toNNReal w z.2) (v z.1.toNNReal w z.2) := by
  filter_upwards [represents_pair n hu hv xu xv] with w hw
  refine (r.truncated_ae n k (x w)).trans ?_
  filter_upwards [hw] with z hz
  simp only [value,hz.1,hz.2]

theorem actual_limit (n : ℕ)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (xu : represents P read (Prod.fst ∘ x) u)
    (xv : represents P read (Prod.snd ∘ x) v) :
    ∀ᵐ w ∂P, ⇑(r.amplitude n (x w)) =ᵐ[Clock.spaceTime n] fun z =>
      (rootAmp r.α r.j (u z.1.toNNReal w z.2) (v z.1.toNNReal w z.2) : ℝ) := by
  filter_upwards [represents_pair n hu hv xu xv] with w hw
  refine (r.amplitude_ae n (x w)).trans ?_
  filter_upwards [hw] with z hz
  simp only [hz.1,hz.2]

end Range
end SHEUnified.Group19.Triangle.Slab
end
