import Actual.PullPaths
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Retains P F Q G p)
variable [F.IsComplete P] [G.IsComplete Q] [G.IsRightContinuous]
variable {D : MarkedPRM δ P F} {B : MarkedPRM δ Q G} (he : B.N = D.N ∘ p)
    {I : ℝ≥0 → Ω → ℝ} {J : Ω → Point → ℝ} {f : Ω × Point → ℝ}

include h he

omit [F.IsComplete P] [G.IsComplete Q] [G.IsRightContinuous] in
theorem Retains.integral (hi : IsIntegral D J I) :
    IsIntegral B (J ∘ p) (fun t => I t ∘ p) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi T ε hε) (fun _ => bot_le) ?_
  intro n
  rw [he]
  exact h.law.measure_preimage_le
    {ω | ∃ t ≤ T, ε < |primitive δ (D.N ω) (J ω) n t - I t ω|}

/-- Pull back the compensated integral, including the local cost and
predictability. This works for general marked integrands. -/
theorem Retains.compensated (hi : Compensated D f I) :
    Compensated B (fun z => f (p z.1,z.2)) (fun t => I t ∘ p) := by
  refine IsIntegral.compensated (g:=fun z => f (p z.1,z.2))
    (h.integral (J:=fun ω x => f (ω,x)) he hi.isIntegral) ?_ ?_
  · have hm := hi.predictable
    unfold MarkedPredictable at hm
    exact hm.comp (h.pred.prodMap (measurable_id (α:=ℝ × ℝ)))
  exact fun T => h.law.quasiMeasurePreserving.ae (hi.localCost T)

theorem Retains.localIdentity {φ : ℝ → ℝ} (hi : LocalIdentity D γ μ X u φ) :
    LocalIdentity B γ μ (process p X) (field p u) φ := by
  obtain ⟨hμ,I,hi,hw⟩ := hi
  exact ⟨hμ,fun t => I t ∘ p,h.compensated he hi,h.law.quasiMeasurePreserving.ae hw⟩

theorem Retains.stable (hi : LocalSolution D γ μ X u) :
    LocalSolution B γ μ (process p X) (field p u) :=
  ⟨hi.admissible,hi.nonzero,h.paths hi.paths,fun f hf => h.localIdentity he (hi.equation f hf)⟩

open Tight.Series
theorem Retains.markedPath {b : Scheme δ.val} (hi : MarkedPath D b γ μ X u) :
    MarkedPath B b γ μ (process p X) (field p u) :=
  ⟨hi.range,h.weak hi.data,fun f hf => h.localIdentity he (hi.equation f hf)⟩

end SHEClosed.Actual.Inclusion
