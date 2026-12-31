import FinitePassage.PhysicalPath

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 l}
    {a γ : ℝ} {δ : Index} {k : ℕ} {t : ℝ≥0}

variable {N : Ω → Measure Point} {π : Λ → Ω}

/-- A coupling of the actual point measures suffices for all these conclusions.
The coupling carries no assertion about the fields or paths. -/
theorem carries_on_extension [G.IsComplete Q] (D : MarkedPRM δ Q G)
    (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1)
    (prob : ∀ E : Set Ω, Q (π ⁻¹' E) = P E)
    (same : ∀ᵐ z ∂Q, N (π z) = select L (D.N z)) :
    Carries P (physicalPath N L μ b hk r) (physicalField N L μ b hk r) := by
  unfold Carries
  apply (projection_ae (π:=π) prob).mp
  filter_upwards [same,stage_cadlag D L μ b hk r] with z hz hX
  simp only [physicalPath,physicalField,hz]
  refine ⟨hX.1,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (hX.2 s.toNNReal (Real.toNNReal_pos.mpr (mem_Ioi.mp hs))).1

theorem physical_marginal [G.IsComplete Q] (D : MarkedPRM δ Q G)
    (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (h : Admissible a γ) (ht : 0 < t)
    (prob : ∀ E : Set Ω, Q (π ⁻¹' E) = P E)
    (same : ∀ᵐ z ∂Q, N (π z) = select L (D.N z)) :
    AEMeasurable (physicalPath N L μ b hk h.range t) P ∧
    P.map (physicalPath N L μ b hk h.range t) =
      (sourceLaw δ).map (observation (madeDriver δ) L μ b hk h.range t) := by
  suffices ha : AEMeasurable (physicalPath N L μ b hk h.range t) P ∧
      P.map (physicalPath N L μ b hk h.range t) =
        Q.map (observation D L μ b hk h.range t) from
    ⟨ha.1,ha.2.trans (observation_law D (madeDriver δ) L μ b hk h ht)⟩
  refine project_marginal prob (observation_meas D L μ b hk h.range h ht) ?_
  filter_upwards [same] with z hz
  simp only [Function.comp_apply,physicalPath,hz]
  exact congrFun (at_positive D L μ b hk h.range ht) z

theorem physical_mild [G.IsComplete Q] (D : MarkedPRM δ Q G)
    (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1)
    (prob : ∀ E : Set Ω, Q (π ⁻¹' E) = P E)
    (same : ∀ᵐ z ∂Q, N (π z) = select L (D.N z)) :
    let u := physicalField N L μ b hk r
    represents P read (path u) u ∧
    StageMild P μ k N (select L (intensity δ)) b γ u := by
  intro u
  constructor
  · unfold represents
    apply (projection_ae (π:=π) prob).mp
    filter_upwards [same,stage_rep D L μ b hk r] with z hz hu
    have he : path u (π z) = path (stage D L μ b hk r) z := by
      apply congrArg encode
      funext t
      change beforeMark L μ b hk r (N (π z)) t = _
      rw [hz]
      rfl
    rw [he]
    simp only [u,physicalField,hz]
    exact hu
  · unfold StageMild
    apply (projection_ae (π:=π) prob).mp
    filter_upwards [same,stage_mild D L μ b hk r] with z hz hu
    have he : marked b γ k u (π z) = marked b γ k (stage D L μ b hk r) z := by
      funext p
      simp only [marked,u,physicalField,hz]
      rfl
    rw [he]
    simp only [u,physicalField,hz]
    exact hu

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.carries_on_extension
#print axioms SHEClosed.Actual.Passage.carries_on_extension
#check @SHEClosed.Actual.Passage.physical_marginal
#print axioms SHEClosed.Actual.Passage.physical_marginal
#check @SHEClosed.Actual.Passage.physical_mild
#print axioms SHEClosed.Actual.Passage.physical_mild
