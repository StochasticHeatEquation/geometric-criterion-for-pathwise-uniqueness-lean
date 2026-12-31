import G19DAdd
import G19DRatio
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.PathSpace
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

variable {Z : Paths.Process Ω} {v : Paths.Field Ω} {δ : FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

/-- The remaining change-of-driver lemma is tested on the integrands,
without using the measure-valued processes or their initial states. -/
def WhiteSubstitution (W B A : WhiteNoise P F) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  ∀ f : ℝ → ℝ, Gaussian.IsTest f →
    let H := Gaussian.integrand γ (u+v) (fun p => f p.2)
    let I := Gaussian.integrand γ u (fun p => f p.2)
    let K := Gaussian.integrand 1 (source 2 γ u v) (fun p => f p.2)
    ∀ (ph : PredictableField F H) (pi : PredictableField F I) (pk : PredictableField F K)
      (li : LocallySquareIntegrable P I) (lk : LocallySquareIntegrable P K),
      ∃ lh : LocallySquareIntegrable P H, ∀ᵐ w ∂P, ∀ t,
        localIntegral A ph lh t w = localIntegral W pi li t w + localIntegral B pk lk t w

def MarkedSubstitution (D B A : MarkedPRM a P F) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  ∀ f : ℝ → ℝ, Gaussian.IsTest f →
    ∀ I K : ℝ≥0 → Ω → ℝ,
      Compensated D (fun p => markField γ u f p.1 p.2) I →
      Compensated B (fun p => markField 1 (source a.val γ u v) f p.1 p.2) K →
      Compensated A (fun p => markField γ (u+v) f p.1 p.2) (I+K)

theorem white_upper {W B A : WhiteNoise P F} (hu : Gaussian.WeakSolution W γ μ U u)
    (hz : Paths.WeakData P F 2 δ Z v)
    {pg : Paths.PredictableField F.predictable (source 2 γ u v)}
    (eq : ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 γ u v) pg f hf)
    (subst : WhiteSubstitution W B A γ u v) :
    Gaussian.WeakSolution A γ (μ+δ) (U+Z) (u+v) := by
  have hx := sum_paths hu.paths hz
  refine ⟨hu.admissible,hx,?_⟩
  intro f hf
  obtain ⟨i,li,hi⟩ := hu.equation f hf
  obtain ⟨k,lk,hk⟩ := eq f hf
  have hf' := hf.1.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ≥0 × ℝ → ℝ))
  let pi := Gaussian.predictable_integrand hu.paths.predictable γ hf'
  let pk := Gaussian.predictable_integrand pg 1 hf'
  let ph := Gaussian.predictable_integrand hx.predictable γ hf'
  obtain ⟨lh,he⟩ := subst f hf ph pi pk li lk
  have l : Tested P μ U f (fun t w => Real.sqrt 2 * localIntegral W pi li t w) := ⟨i,hi⟩
  have r : Tested P δ Z f (fun t w => Real.sqrt 2 * localIntegral B pk lk t w) := ⟨k,hk⟩
  have h := sum_tested (L := fun t w => Real.sqrt 2 * localIntegral A ph lh t w) l r
    (he.mono fun w hw t => by rw [hw t,mul_add])
  exact ⟨h.1,lh,h.2⟩

theorem marked_upper {D B A : MarkedPRM a P F} (hu : LocalWeakSolution D γ μ U u)
    (hz : Paths.WeakData P F a.val δ Z v)
    (eq : ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ Z (source a.val γ u v) f)
    (subst : MarkedSubstitution D B A γ u v) :
    LocalWeakSolution A γ (μ+δ) (U+Z) (u+v) := by
  refine ⟨hu.admissible,sum_paths hu.paths hz,?_⟩
  intro f hf
  obtain ⟨i,I,ci,hi⟩ := hu.equation f hf
  obtain ⟨k,K,ck,hk⟩ := eq f hf
  have l : Tested P μ U f I := ⟨i,hi⟩
  have r : Tested P δ Z f K := ⟨k,hk⟩
  have h := sum_tested (L := I+K) l r (ae_of_all _ fun _ _ => rfl)
  exact ⟨h.1,I+K,subst f hf I K ci ck,h.2⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.WhiteSubstitution
#print axioms SHEUnified.Group19.Triangle.WhiteSubstitution
#check @SHEUnified.Group19.Triangle.MarkedSubstitution
#print axioms SHEUnified.Group19.Triangle.MarkedSubstitution
#check @SHEUnified.Group19.Triangle.white_upper
#print axioms SHEUnified.Group19.Triangle.white_upper
#check @SHEUnified.Group19.Triangle.marked_upper
#print axioms SHEUnified.Group19.Triangle.marked_upper
