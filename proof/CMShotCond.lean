import CMSourcePair
import Unified.Theory09.Expect
import Unified.Theory09.BandProduct

/-! Compensation conditional on the full history at the cut. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

def shot (D : MarkedPRM a P F) (f : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p, f (ω,p) ∂D.N ω

def compensator (a : Index) (f : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p, f (ω,p) ∂intensity a

theorem shot_mean (hp : MarkedPredictable F f)
    (hi : Integrable f (P.prod (intensity a))) (ht : cutOffAt t f) :
    Integrable (shot D f) P ∧
    (∫ ω, shot D f ω ∂P) = ∫ ω, compensator a f ω ∂P := by
  obtain ⟨i,h⟩ := value_centered D hp hi t
  have ij : Integrable (compensator a f) P := hi.integral_prod_left
  have e : shot D f = D.value f t + compensator a f := by
    funext ω
    rw [Pi.add_apply,MarkedPRM.value,← total_eq_value_aux a _ ht,compensatedTotal]
    exact (sub_add_cancel _ _).symm
  rw [e,integral_add' i ij,h,zero_add]
  exact ⟨i.add ij,rfl⟩

theorem shot_cond (hp : MarkedPredictable F f) (hi : Integrable f (P.prod (intensity a)))
    (hs : ∀ ω (p : Point), p.1 ≤ s → f (ω,p) = 0) (ht : cutOffAt t f) :
    P[shot D f | F s] =ᵐ[P] P[compensator a f | F s] := by
  have ij : Integrable (compensator a f) P := hi.integral_prod_left
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) ij
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro E hE _
  rw [setIntegral_condExp (F.le s) (shot_mean D hp hi ht).1 hE]
  let g := (futureSet s E).indicator f
  have hcut : cutOffAt t g := by
    intro ω p hp'
    simp [g,indicator,ht ω p hp']
  have eq := (shot_mean D (hp.futureSet hE) (hi.indicator (futureSet_meas hE)) hcut).2
  have e (ω : Ω) : (fun p => g (ω,p)) =
      E.indicator (fun z => fun p => f (z,p)) ω := by
    funext p
    by_cases h1 : s < p.1
    · by_cases h2 : ω ∈ E <;> simp [g,futureSet,h1,h2]
    · by_cases h2 : ω ∈ E <;> simp [g,futureSet,h1,h2,hs ω p (le_of_not_gt h1)]
  have read (M : Ω → Measure Point) (ω : Ω) :
      (∫ p, g (ω,p) ∂M ω) = E.indicator (fun z => ∫ p, f (z,p) ∂M z) ω := by
    rw [e ω]
    by_cases h1 : ω ∈ E <;> simp [h1]
  have e1 : shot D g = E.indicator (shot D f) := funext (read D.N)
  have e2 : compensator a g = E.indicator (compensator a f) :=
    funext (read (fun _ => intensity a))
  rw [e1,e2,integral_indicator (F.le s _ hE),integral_indicator (F.le s _ hE)] at eq
  exact eq

end DotCM.Gate
#check @DotCM.Gate.shot_mean
#print axioms DotCM.Gate.shot_mean
#check @DotCM.Gate.shot_cond
#print axioms DotCM.Gate.shot_cond
