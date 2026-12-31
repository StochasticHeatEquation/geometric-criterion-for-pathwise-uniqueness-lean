import FinitePassage.Transport
import FinitePassage.Stages

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 SHEUnified.G20Desc Unified.Theory14.Source
universe u

private theorem preserves {A B : Type*} [ma : MeasurableSpace A] [mb : MeasurableSpace B]
    {R : Measure A} {P : Measure B} {f : A → B}
    (hm : Measurable f) (hp : R.map f = P) : MeasurePreserving f R P := ⟨hm,hp⟩

theorem Lift.upper {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {δ : Index} {k : ℕ}
    {N : Ω → Measure Point} {L : Layer δ k} (h : Lift P F N L) :
    ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ))
      (_ : G.IsComplete R) (_ : G.IsRightContinuous)
      (D : MarkedPRM δ R G) (π : Λ → Ω),
      MeasurePreserving π R P ∧ ∀ᵐ z ∂R, N (π z) = select L (D.N z) := by
  obtain ⟨R,hR,D,d,e⟩ := h
  have hm : Measurable[ambient R,m] (Prod.fst : Ω × Cloud → Ω) :=
    measurable_fst.mono (completion_le R) le_rfl
  have hp : @Measure.map _ _ (ambient R) m Prod.fst (completedLaw R) = P := by
    ext s hs
    rw [Measure.map_apply hm hs]
    exact d s
  refine ⟨Ω × Cloud,ambient R,completedLaw R,(show IsProbabilityMeasure (completedLaw R) from inferInstance),
    SHEUnified.G20Desc.usual (together F rainHistory) R,
    usual_complete (together F rainHistory) R,(show (SHEUnified.G20Desc.usual (together F rainHistory) R).IsRightContinuous from inferInstance),usualPRM D,Prod.fst,?_,e⟩
  exact preserves (ma:=ambient R) hm hp

theorem law_on_extension {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Λ : ℕ → Type*} [l : ∀ n, MeasurableSpace (Λ n)]
    {Q : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (Q n)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ n, Ωn n → E} {Z : Ω → E} {π : ∀ n, Λ n → Ωn n}
    (h : TendstoInDistribution X atTop Z Pn P)
    (hp : ∀ n, MeasurePreserving (π n) (Q n) (Pn n)) :
    TendstoInDistribution (fun n => X n ∘ π n) atTop Z Q P := by
  have hx (n) : AEMeasurable (X n) ((Q n).map (π n)) := by
    rw [(hp n).map_eq]
    exact h.forall_aemeasurable n
  refine ⟨fun n => (hx n).comp_aemeasurable (hp n).measurable.aemeasurable,
    h.aemeasurable_limit,?_⟩
  refine h.tendsto.congr' (Eventually.of_forall fun n => ?_)
  have he : (Pn n).map (X n) = (Q n).map (X n ∘ π n) := by
    rw [← (hp n).map_eq]
    exact (hx n).map_map_of_aemeasurable (hp n).measurable.aemeasurable
  rw! [he]
  rfl

theorem sheet_on_extension {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {δ : Index} {k : ℕ} {a γ : ℝ}
    (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1)
    {U : Type*} {N : U → Measure Point} {x : U} {z : Ω}
    (h : N x = select L (D.N z)) :
    (path (physicalField N L μ b hk r) x,originalSheet N (select L (intensity δ)) x) =
      (path (stage D L μ b hk r) z,finiteSheet D L z) := by
  have hm : originalMarks (N x) := h.symm ▸ selected_marks_nonneg L (D.N z)
  rw [(original_agrees k N (select L (intensity δ)) b γ (physicalField N L μ b hk r) x
    hm (selected_marks_nonneg L (intensity δ))).1]
  apply Prod.ext
  · apply congrArg encode
    funext t
    change beforeMark L μ b hk r (N x) t = _
    rw [h]
    rfl
  · change physicalSheet N (select L (intensity δ)) x = finiteSheet D L z
    funext i
    simp only [physicalSheet,finiteSheet,finiteNoise,Driven.observed,h]

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.Lift.upper
#print axioms SHEClosed.Actual.Passage.Lift.upper
#check @SHEClosed.Actual.Passage.law_on_extension
#print axioms SHEClosed.Actual.Passage.law_on_extension
#check @SHEClosed.Actual.Passage.sheet_on_extension
#print axioms SHEClosed.Actual.Passage.sheet_on_extension
