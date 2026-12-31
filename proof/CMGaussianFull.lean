import CMMixDynamics

/-! Full target gaussian-translated-source-proof.
Original statement SHA256 5154fb45f495c9e14761fc6af78a1e5b7ea20fd4602fb6feb9666f42334595e5.
B106 production commit 08cf6cdcd5f12802b24259872f4cc8316a2ceb9e.
The last theorem chooses the common strong reader before the ambient
space, white noise, initial random measure, and rectangle. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified Unified.Local16
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
namespace DotCM.Mix
open Canon
open SHEClosed.Actual.Limit (Plane)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ γ : ℝ}

variable {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {g : Ω → FiniteMeasure ℝ}

theorem ordinary_on_input (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (hg : Measurable[F 0] g) :
    OrdinarySolution W ξ γ g (fun t ω => solution r (g ω) (Couple.whiteCode W ω) t) := by
  letI : IsProbabilityMeasure (P.map g) := map_probability (hg.mono (F.le 0) le_rfl)
  have h := ordinary_random W (P.map g) hξ hγ hr
  have hi := initial_indep W hg
  have mp := input_mp W (P.map g) hg rfl hi
  have ha := input_at W (P.map g) hg rfl hi
  have hn (A : NoiseSet) :
      (fun ω => (driver W (P.map g)).value A (readInput W (P.map g) g ω)) =ᵐ[P] W.value A :=
    EventuallyEq.rfl
  have hd := Couple.paths_lift mp ha h.data
  refine ⟨hd,fun ψ hψ => ?_⟩
  obtain ⟨p,l,he⟩ := h.equation ψ hψ
  have k := Couple.white_pred ha p
  have hu := Couple.dynamic_pull (W:=driver W (P.map g)) (V:=W)
    (f:=readInput W (P.map g) g) mp ha hn p l he k rfl
  exact ⟨k,hu⟩

theorem gaussian_translated_source_family
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (hg : Measurable[F 0] g) (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
    let Φ := solution r
    let U := translated W g Φ B
    ‖unitCell B‖ = 1 ∧
    Shift.RandomPaths P F 2 g U (leftDensity U) ∧
    ∀ f, Gaussian.IsTest f →
      ∃ (p : PredictableField F (tested ξ γ U f))
        (l : LocallySquareIntegrable P (tested ξ γ U f)),
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Integrable f (g ω : Measure ℝ) ∧ Integrable f (U t ω : Measure ℝ) ∧
          Integrable (deriv (deriv f)) (U t ω : Measure ℝ) ∧
          IntegrableOn (Gaussian.drift U f ω) (Ioc 0 (t:ℝ)) volume ∧
          IntegrableOn (fun z : Plane =>
            tested ξ γ U f z.1.toNNReal ω z.2 * unitCell B z)
            (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume ∧
          Gaussian.pair (U t ω) f = Gaussian.pair (g ω) f +
            (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift U f ω s) +
            Real.sqrt 2 * localIntegral W p l t ω +
            Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
              ∫ y : ℝ, tested ξ γ U f s.toNNReal ω y * unitCell B (s,y)) := by
  letI : IsProbabilityMeasure (P.map g) := map_probability (hg.mono (F.le 0) le_rfl)
  exact gaussian_translated_source_given W hξ hγ hg (solution r) (solution_meas hr.measurable)
    (ordinary_random W (P.map g) hξ hγ hr) B hB

universe w

/-- A single measurable reader from the actual audited regularization
theorem gives both solutions. The only hypotheses concern the original
parameters, white noise, random start and positive-volume cell. -/
theorem gaussian_translated_source_full (ξ γ : ℝ)
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws WhiteData) (_ : IsMarkovKernel K) (r : Strong.Reader WhiteData),
      Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r ∧
      Strong.WhiteRestart.{w} ρ r ∧
      let Φ := solution r
      Measurable (Function.uncurry Φ) ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
        (g : Ω → FiniteMeasure ℝ), Measurable[F 0] g →
        OrdinarySolution W ξ γ g (fun t ω => Φ (g ω) (Couple.whiteCode W ω) t) ∧
        ∀ B : NoiseSet, 0 < volume.real B.carrier →
        let U := translated W g Φ B
        ‖unitCell B‖ = 1 ∧
        Shift.RandomPaths P F 2 g U (leftDensity U) ∧
        ∀ f, Gaussian.IsTest f →
          ∃ (p : PredictableField F (tested ξ γ U f))
            (l : LocallySquareIntegrable P (tested ξ γ U f)),
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
              Integrable f (g ω : Measure ℝ) ∧ Integrable f (U t ω : Measure ℝ) ∧
              Integrable (deriv (deriv f)) (U t ω : Measure ℝ) ∧
              IntegrableOn (Gaussian.drift U f ω) (Ioc 0 (t:ℝ)) volume ∧
              IntegrableOn (fun z : Plane =>
                tested ξ γ U f z.1.toNNReal ω z.2 * unitCell B z)
                (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume ∧
              Gaussian.pair (U t ω) f = Gaussian.pair (g ω) f +
                (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift U f ω s) +
                Real.sqrt 2 * localIntegral W p l t ω +
                Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
                  ∫ y : ℝ, tested ξ γ U f s.toNNReal ω y * unitCell B (s,y)) := by
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,_⟩ :=
    Strong.white_regular_input.{w} (whole hξ).regular (admissible hγ)
  refine ⟨ρ,hρ,K,hK,r,hr,hs,solution_meas hr.measurable,?_⟩
  intro Ω m P hP F hF hR W g hg
  exact ⟨ordinary_on_input W hξ hγ hr hg,fun B hB =>
    gaussian_translated_source_family W hξ hγ hr hg B hB⟩

end DotCM.Mix
#check @DotCM.Mix.ordinary_on_input
#print axioms DotCM.Mix.ordinary_on_input
#check @DotCM.Mix.gaussian_translated_source_family
#print axioms DotCM.Mix.gaussian_translated_source_family
#check @DotCM.Mix.gaussian_translated_source_full
#print axioms DotCM.Mix.gaussian_translated_source_full
