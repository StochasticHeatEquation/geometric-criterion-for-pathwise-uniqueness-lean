import L08Weak.CMSourceVersion

/-! Pre-mild information on a nonnegative normalized difference. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}
open DotCMCompact.SignedMild Unified.Mild Unified.Gaussian Unified.Stable
open scoped BoundedContinuousFunction
variable {q γ a : ℝ} {S : Kernel Ω Source.Z} {X : Paths.Process Ω} {u : Paths.Field Ω}

def realField (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) := (u t ω y : ℝ)

structure FieldCore (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  adapted : Adapted F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  clock : ∀ᵐ ω ∂P, Tail.clock a 0 1 H ω ≠ ∞
  square : ∀ᵐ ω ∂P, MemLp (realD (realField u) ω) 2 (slab 0 1)

theorem field_left (d : FieldCore P F a γ X u H) :
    LeftDensity P X 0 (realField u) := by
  filter_upwards [Measure.ae_ae_of_ae_prod d.left] with ω hω
  filter_upwards [hω] with s hs f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := d.pred
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  have hz : Function.leftLim (fun _ : ℝ≥0 => (0 : FiniteMeasure ℝ)) s.toNNReal = 0 :=
    continuousWithinAt_const.leftLim_eq
  change pair _ f - pair (Function.leftLim (fun _ : ℝ≥0 => (0 : FiniteMeasure ℝ)) s.toNNReal) f = _
  rw [hz,pair,hs,Paths.densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp [pair,realField,NNReal.smul_def,mul_comm]

theorem zero_cad (P : Measure Ω) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => (0 : Paths.Process Ω) t ω) :=
  ae_of_all _ (fun _ => continuous_const.isCadlag)

theorem field_mass (μ : FiniteMeasure ℝ) :
    pair μ (fun _ => 1) - pair 0 (fun _ => 1) = (μ.mass : ℝ) := by
  simp [pair,measureReal_def,← FiniteMeasure.ennreal_mass]

theorem field_mild (hs : FiniteCharge P S q)
    {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → E 0 1}
    (he : ∀ᵐ ω ∂P, ∀ t, cutOp (M t ω) = N t ω)
    (h : ∀ᵐ ω ∂P, ∃ k : MemLp (realD (realField u) ω) 2 (slab 0 1),
        k.toLp _ = N 1 ω + DotCMCompact.SignedSource.sourceTerm (finiteVersion S ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Local17.Short.strip 0 1,
      (u z.1.toNNReal ω z.2 : ℝ) = (M 1 ω + Source.Moment.input S 1 ω : Conv.Space) z := by
  filter_upwards [hs.finite,version_eq hs,he,h] with ω hf hv hi hk
  obtain ⟨k,hk⟩ := hk
  rw [← hi 1,DotCMCompact.SignedSource.sourceTerm,hv] at hk
  exact cut_mild (h:=k) hk

end DotCM.Mix
#check @DotCM.Mix.field_left
#print axioms DotCM.Mix.field_left
#check @DotCM.Mix.zero_cad
#print axioms DotCM.Mix.zero_cad
#check @DotCM.Mix.field_mass
#print axioms DotCM.Mix.field_mass
#check @DotCM.Mix.field_mild
#print axioms DotCM.Mix.field_mild
