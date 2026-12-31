import Unified.Local16.TiltProjection

/-! Full vector identification, simultaneously at all input times up to T.
The original integral is the one defined by the Foundation Hilbert basis. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E} {L : ℝ≥0 → Ω → E}

variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E} {J : ℝ≥0 → Ω → E}
  {U : ℝ≥0 → Ω → ℝ → E}

theorem JumpTilt.hilbert_identity [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Tail.Pred F U) (hJ : Tail.Jump b D U 0 T univ J)
    (hc : ∀ ω, IntegrableOn (fun p => c.field l u (ω,p) •
      marked (fun w s => U s w) (ω,p)) (before T) (intensity a))
    (hL : Vector.Converges (Q T) T
      (c.primitives D l u (marked (fun w s => U s w))) L) :
    ∀ᵐ ω ∂Q T, ∀ t ≤ T,
      J t ω = L t ω + c.biasIntegral l u (marked (fun w s => U s w)) t ω := by
  let V := marked (fun w s => U s w)
  have hp : Vector.Pred F V := (marked_pred (H := fun w s => U s w) h).1
  let g := fun i => markedSlice (fun ω s y => Tail.component b U i s ω y) 0 T univ
  let R := fun i => innerSL ℝ (b i)
  have he (i : ι) (ω : Ω) (p : Point) (h₀ : 0 < p.1) (ht : p.1 ≤ T) :
      g i (ω,p) = R i (V (ω,p)) := by
    have hm : p ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T := ⟨trivial,h₀,ht⟩
    simp only [g,markedSlice,indicator_of_mem hm,Tail.component,V,marked,R,
      innerSL_apply_apply,inner_smul_right,mul_comm]
  have hd (i : ι) (z : Ω × Point) : ‖g i z‖ ≤ ‖R i‖ * ‖V z‖ := by
    by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T
    · rw [he i z.1 z.2 hz.2.1 hz.2.2]
      exact (R i).le_opNorm _
    · rw [show g i z = 0 from indicator_of_notMem hz _,norm_zero]
      positivity
  have hi (i : ι) := j.coordinate hs hp (R i) (hJ.2.2 i) (hd i) (he i) hc hL
  filter_upwards [ae_all_iff.mpr hi] with ω hw t ht
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i t ht

end Unified.Local16.Control
