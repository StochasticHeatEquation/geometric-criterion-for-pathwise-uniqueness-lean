import G19OpenStart
import G19TriLimits
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Local17.Physical
open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u z : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U Z : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {γ : ℝ} {W B : WhiteNoise P F}

def ProvidesRotation : Prop :=
  ∀ {Λ : Type w} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} [J.IsComplete Q] [J.IsRightContinuous]
    {D E : WhiteNoise Q J} {r s : Scalar Λ}, whitePair D E → UnitWeights J 2 r s →
    ∃ A : WhiteNoise Q J, WhiteRotation D E A r s

theorem white_by_rotation (rot : ProvidesRotation.{w}) (p : whitePair W B)
    (hu : Gaussian.WeakSolution W γ μ U u) (hz : Paths.WeakData P F 2 δ Z z)
    {pg : Paths.PredictableField F.predictable (source 2 γ u z)}
    (eq : ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf) :
    ∃ A : WhiteNoise P F,
      WhiteRotation W B A (leftWeight 2 γ u z) (rightWeight 2 γ u z) ∧
      WhiteOutput W B A γ μ δ U Z u z := by
  obtain ⟨A,r⟩ := rot p (concrete_weights (by norm_num : (0:ℝ)<2) hu.admissible.1 hu.paths.predictable hz.predictable)
  exact ⟨A,r,white_output p hu hz eq (white_substitution hu.admissible.1 hu.paths.predictable hz.predictable r)⟩

theorem white_critical_of_rotation (rot : ProvidesRotation.{0}) :
    FullCouplings.{0} none (1/2) := by
  intro μ δ
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,E,X,V,x,y,p,hu,hz,pg,eq⟩ := white_critical_seeds μ δ
  obtain ⟨A,_,out⟩ := white_by_rotation rot p hu hz.paths eq
  exact ⟨{ Ω := Λ, P := R, F := H, U := X, V := V,
           u := x, v := y, actual := ⟨D,E,A,out⟩ }⟩

theorem white_stages_by_rotation (rot : ProvidesRotation.{w}) (pair : whitePair W B)
    (h : Admissible 2 γ) (hu : Gaussian.WeakSolution W γ μ U u)
    (hv : StageFields P F v)
    (eq : ∀ n, Averaged P δ (v n) (stageMultiplier h B hu.paths.predictable (white_local_full hu) hv n).noise) :
    ∃ (Λ : Type w) (l : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (J : Filtration ℝ≥0 l) (_ : J.IsComplete Q)
      (_ : J.IsRightContinuous) (p : Λ → Ω) (W' B' A : WhiteNoise Q J)
      (V : Paths.Process Λ) (z : Paths.Field Λ),
      Protects P F Q J p ∧ whitePair W' B' ∧
      (∀ A, W'.value A = W.value A ∘ p) ∧ (∀ A, B'.value A = B.value A ∘ p) ∧
      WhiteRotation W' B' A (leftWeight 2 γ (Inclusion.field p u) z) (rightWeight 2 γ (Inclusion.field p u) z) ∧
      WhiteOutput W' B' A γ μ δ (process p U) V (Inclusion.field p u) z := by
  obtain ⟨Λ,l,Q,hQ,J,hc,hr,p,D,E,V,y,hp,pp,e1,e2,lo,hz,_,pg,g⟩ := white_triangular pair h hu hv eq
  obtain ⟨A,r,out⟩ := white_by_rotation rot pp lo hz g
  exact ⟨Λ,l,Q,hQ,J,hc,hr,p,D,E,A,V,y,hp,pp,e1,e2,r,out⟩

theorem white_coupling_by_rotation (rot : ProvidesRotation.{w}) (pair : whitePair W B)
    (h : Admissible 2 γ) (hu : Gaussian.WeakSolution W γ μ U u)
    (hv : StageFields P F v)
    (eq : ∀ n, Averaged P δ (v n) (stageMultiplier h B hu.paths.predictable (white_local_full hu) hv n).noise) :
    Nonempty (Coupling.{w} none γ μ δ) := by
  obtain ⟨Λ,l,Q,hQ,J,hc,hr,p,D,E,A,V,y,_,_,_,_,_,out⟩ := white_stages_by_rotation rot pair h hu hv eq
  exact ⟨{ Ω := Λ, P := Q, F := J, U := process p U, V := V,
           u := Inclusion.field p u, v := y, actual := ⟨D,E,A,out⟩ }⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.ProvidesRotation
#print axioms SHEUnified.Group19.Triangle.ProvidesRotation
#check @SHEUnified.Group19.Triangle.white_by_rotation
#print axioms SHEUnified.Group19.Triangle.white_by_rotation
#check @SHEUnified.Group19.Triangle.white_critical_of_rotation
#print axioms SHEUnified.Group19.Triangle.white_critical_of_rotation
#check @SHEUnified.Group19.Triangle.white_stages_by_rotation
#print axioms SHEUnified.Group19.Triangle.white_stages_by_rotation
#check @SHEUnified.Group19.Triangle.white_coupling_by_rotation
#print axioms SHEUnified.Group19.Triangle.white_coupling_by_rotation

