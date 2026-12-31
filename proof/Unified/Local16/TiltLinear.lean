import Unified.Local16.TiltHilbert
import Unified.Local16.HeatStop

/-! A bounded transform changes the truncation masks. Identify both
limits through the same original scalar compensated integrals. -/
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

variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E} {J M : ℝ≥0 → Ω → E}
  {U V : ℝ≥0 → Ω → ℝ → E}

theorem JumpTilt.linear_identity [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Tail.Pred F U) (R : E →L[ℝ] E) (hv : ∀ s ω y, V s ω y = R (U s ω y))
    (hJ : Tail.Jump b D V 0 T univ J)
    (hc : ∀ ω, IntegrableOn (fun p => c.field l u (ω,p) •
      marked (fun w s => U s w) (ω,p)) (before T) (intensity a))
    (hL : Vector.Converges (Q T) T
      (c.primitives D l u (marked (fun w s => U s w))) L) :
    ∀ᵐ ω ∂Q T, ∀ t ≤ T,
      J t ω = R (L t ω + c.biasIntegral l u (marked (fun w s => U s w)) t ω) := by
  let W := marked (fun w s => U s w)
  have hp : Vector.Pred F W := (marked_pred (H := fun w s => U s w) h).1
  let g := fun i => markedSlice (fun ω s y => Tail.component b V i s ω y) 0 T univ
  let A := fun i => (innerSL ℝ (b i)).comp R
  have he (i : ι) (ω : Ω) (p : Point) (h₀ : 0 < p.1) (ht : p.1 ≤ T) :
      g i (ω,p) = A i (W (ω,p)) := by
    have hm : p ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T := ⟨trivial,h₀,ht⟩
    simp only [g,markedSlice,indicator_of_mem hm,Tail.component,W,marked,A,hv,
      ContinuousLinearMap.comp_apply,map_smul,innerSL_apply_apply,smul_eq_mul,mul_comm]
  have hd (i : ι) (z : Ω × Point) : ‖g i z‖ ≤ ‖A i‖ * ‖W z‖ := by
    by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T
    · rw [he i z.1 z.2 hz.2.1 hz.2.2]
      exact (A i).le_opNorm _
    · rw [show g i z = 0 from indicator_of_notMem hz _,norm_zero]
      positivity
  have hi (i : ι) := j.coordinate hs hp (A i) (hJ.2.2 i) (hd i) (he i) hc hL
  filter_upwards [ae_all_iff.mpr hi] with ω hw t ht
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i t ht

theorem JumpTilt.commute [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Tail.Pred F U) (R : E →L[ℝ] E) (hv : ∀ s ω y, V s ω y = R (U s ω y))
    (hV : Tail.Pred F V) (hJ : Tail.Jump b D V 0 T univ J)
    (hc : ∀ ω, IntegrableOn (fun p => c.field l u (ω,p) •
      marked (fun w s => U s w) (ω,p)) (before T) (intensity a))
    (hL : Vector.Converges (Q T) T
      (c.primitives D l u (marked (fun w s => U s w))) L)
    (hM : Vector.Converges (Q T) T
      (c.primitives D l u (marked (fun w s => V s w))) M) :
    ∀ᵐ ω ∂Q T, ∀ t ≤ T, M t ω = R (L t ω) := by
  let f := fun ω p => c.field l u (ω,p) • marked (fun w s => U s w) (ω,p)
  let g := fun ω p => c.field l u (ω,p) • marked (fun w s => V s w) (ω,p)
  have hg (ω) : g ω = fun p => R (f ω p) := by
    funext p
    simp only [g,f,marked,hv,map_smul]
  have hi (ω) : IntegrableOn (g ω) (before T) (intensity a) := by
    rw [hg]
    exact R.integrable_comp (hc ω)
  filter_upwards [j.linear_identity hs h R hv hJ hc hL,
    j.hilbert_identity hs hV hJ hi hM] with ω h₁ h₂ t ht
  have he := (h₂ t ht).symm.trans (h₁ t ht)
  rw [map_add] at he
  have hf : IntegrableOn (f ω) (before t) (intensity a) :=
    (hc ω).mono_set (fun _ hp => le_trans hp ht)
  change M t ω + (∫ p in before t, g ω p ∂intensity a) =
      R (L t ω) + R (∫ p in before t, f ω p ∂intensity a) at he
  rw [hg,← R.integral_comp_comm hf] at he
  exact add_right_cancel he

end Unified.Local16.Control
