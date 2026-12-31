import R5RawWhite
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian DotCMCompact.SignedMild
open SHEUnified.Group22.PathReader (leftDensity)
variable {H H' : ℝ≥0 → Ω → ℝ → ℝ}

theorem swap_coeff (d : SpatialData P F γ X u H) (p : Tail.Pred F H')
    (he : ∀ᵐ ω ∂P, ∀ t y, H' t ω y = H t ω y) :
    SpatialData P F γ X u H' := by
  refine ⟨d.cadlag,d.pred,d.left,?_,p,d.square⟩
  filter_upwards [d.amplitude,he] with ω ha hω
  simp only [hω]
  exact ha

theorem swap_weak [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {g : WhiteInput W (Tail.window 0 1 H)}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}
    (d : WeakWhiteSigned g X 0 S) (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) :
    WeakWhiteSigned g Y 0 S := by
  intro f hf
  filter_upwards [d f hf,he] with ω h hω
  intro t ht
  simpa only [drift,hω] using h t ht

omit m in
theorem swap_field {s h : ℝ≥0} {k x : ℝ} {z : Ω → Strong.Cad} {ω : Ω}
    (e : ∀ t, cut s z t ω = X t ω) (t : ℝ≥0) :
    Zoom.field h k x (leftDensity X) t ω = read s h k x z t ω := by
  have ee : (fun t => X t ω) = fun t => cut s z t ω := funext fun t => (e t).symm
  funext y
  simp only [read,Zoom.field,leftDensity,ee]

omit m in
theorem swap_amp (b : Strong.Fixed a) (γ : ℝ) {ω : Ω} {t : ℝ≥0} (h : u t ω = v t ω) :
    amplitude b.scheme γ u t ω = amplitude b.scheme γ v t ω := by
  funext y
  simp only [amplitude,Strong.Fixed.scheme,h]

omit m in
theorem swap_slope (A : Set Ω) (b : Strong.Fixed a) (γ : ℝ)
    {u' v' : Paths.Field Ω} {ω : Ω} {t : ℝ≥0}
    (hu : u t ω = u' t ω) (hv : v t ω = v' t ω) (y : ℝ) :
    coeff A b γ u v t ω y = coeff A b γ u' v' t ω y := by
  by_cases hw : ω ∈ A
  · simp only [coeff,Tail.mask,indicator_of_mem hw,slopeTerm,swap_amp b γ hu,swap_amp b γ hv]
  simp [coeff,Tail.mask,hw]

end DotCM.Fields
#check @DotCM.Fields.swap_coeff
#print axioms DotCM.Fields.swap_coeff
#check @DotCM.Fields.swap_weak
#print axioms DotCM.Fields.swap_weak
#check @DotCM.Fields.swap_field
#print axioms DotCM.Fields.swap_field
#check @DotCM.Fields.swap_amp
#print axioms DotCM.Fields.swap_amp
#check @DotCM.Fields.swap_slope
#print axioms DotCM.Fields.swap_slope
