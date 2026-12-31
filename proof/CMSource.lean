import CMCell
import CMRead
import PathReader22
import Unified.CoupleEquation

/-! Original target gaussian-translated-source-proof.
Statement SHA256 5154fb45f495c9e14761fc6af78a1e5b7ea20fd4602fb6feb9666f42334595e5.
The ordinary solution for the given random start is the strong-regularization
input. No assumption is made about the solution evaluated at translated data. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

open Unified
open SHEUnified.Group22.PathReader (leftDensity)
open Canon

variable (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
  (ν : Measure (FiniteMeasure ℝ)) [IsProbabilityMeasure ν]
  {g : Ω → FiniteMeasure ℝ} {ξ γ : ℝ}

abbrev SolutionMap := FiniteMeasure ℝ → (Couple.WhiteIndex → ℝ) → ℝ≥0 → FiniteMeasure ℝ

def tested (ξ γ : ℝ) (U : Paths.Process Ω) (f : ℝ → ℝ) :=
  Couple.testField (Couple.shifted univ ξ γ) (leftDensity U) f

theorem tested_eq (ξ γ : ℝ) (U : Paths.Process Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    tested ξ γ U f t ω y =
      f y * ((max 0 (leftDensity U t ω y : ℝ) + ξ) ^ γ - ξ ^ γ) := by
  simp [tested,Couple.testField,Couple.shifted]

def ordinary (Φ : SolutionMap) : Paths.Process (Sample W ν) :=
  fun t x => Φ (start W ν x) (Couple.whiteCode (driver W ν) x) t

def translatedCode (B : NoiseSet) (ω : Ω) (i : Couple.WhiteIndex) :=
  Couple.whiteCode W ω i + volume.real ((Couple.whiteRect i).carrier ∩ B.carrier) /
    Real.sqrt (volume.real B.carrier)

def translated (g : Ω → FiniteMeasure ℝ) (Φ : SolutionMap) (B : NoiseSet) : Paths.Process Ω :=
  fun t ω => Φ (g ω) (translatedCode W B ω) t

theorem translated_eq (g : Ω → FiniteMeasure ℝ) (Φ : SolutionMap) (B : NoiseSet) :
    translated W g Φ B = fun t ω =>
      ordinary W ν Φ t (readPlus W ν g (unitCell B) ω) := by
  have e (ω : Ω) : translatedCode W B ω =
      Couple.whiteCode (driver W ν) (readPlus W ν g (unitCell B) ω) := by
    funext i
    rw [translatedCode,← cell_overlap B (Couple.whiteRect i)]
    rfl
  funext t ω
  rw [translated,e]
  rfl

/-- Precisely the *ordinary* random-start equation, using the accepted
filtration-independent reader. All integrals here are SheTheorem integrals. -/
structure OrdinarySolution (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    (ξ γ : ℝ) (g : Ω → FiniteMeasure ℝ) (U : Paths.Process Ω) : Prop where
  data : Shift.RandomPaths P F 2 g U (leftDensity U)
  equation : ∀ f, Gaussian.IsTest f →
    ∃ (p : PredictableField F (tested ξ γ U f)) (l : LocallySquareIntegrable P (tested ξ γ U f)),
      Shift.Dynamics P g U f (fun t ω => Real.sqrt 2 * localIntegral W p l t ω)

/-- The shift is applied to every bounded rational input rectangle. The
given ordinary filtration and noise still drive the translated equation.
The exceptional event can depend on the smooth test, and never on t. -/
theorem gaussian_translated_source
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hg : Measurable[F 0] g) (hl : P.map g = ν) (hi : IndepFun (totalWhite W) g P)
    (Φ : SolutionMap) (hΦ : Measurable (Function.uncurry Φ))
    (h : OrdinarySolution (driver W ν) ξ γ (start W ν) (ordinary W ν Φ))
    (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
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
          Gaussian.pair (U t ω) f = Gaussian.pair (g ω) f +
            (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift U f ω s) +
            Real.sqrt 2 * localIntegral W p l t ω +
            Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
              ∫ y : ℝ, tested ξ γ U f s.toNNReal ω y * unitCell B (s,y)) := by
  let R := readPlus W ν g (unitCell B)
  let X := ordinary W ν Φ
  let Y := fun t ω => X t (R ω)
  have hp := readPlus_qmp W ν hg hl hi (unitCell B)
  have ha := readPlus_at W ν hg hl hi (unitCell B)
  have hY : Adapted F Y := fun t => (h.data.adapted t).comp (ha t)
  have hu : Paths.RepresentsLeft P Y (leftDensity Y) :=
    (hp.prodMap (QuasiMeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).ae h.data.leftDensity
  have hy : Shift.RandomPaths P F 2 g Y (leftDensity Y) :=
    ⟨hY,hp.ae h.data.initial,hp.ae h.data.cadlag,fun e => hp.ae (h.data.gaussian e),
      SHEUnified.Group22.PathReader.predictable hY,hu⟩
  rw [translated_eq W ν g Φ B]
  refine ⟨unitCell_norm B hB,hy,?_⟩
  intro f hf
  obtain ⟨p,l,hd⟩ := h.equation f hf
  obtain ⟨k,m',he⟩ := readPlus_integral W ν hg hl hi (unitCell B) p l
  refine ⟨k,m',?_⟩
  filter_upwards [hp.ae hd,he] with ω hw hw' t
  obtain ⟨h1,h2,h3,h4⟩ := hw.2 t
  refine ⟨hw.1,h1,h2,h3,?_⟩
  rw [hw' t,mul_add,← add_assoc] at h4
  exact h4

end DotCM

#check @DotCM.gaussian_translated_source
#print axioms DotCM.unitCell_norm
#print axioms DotCM.unitCell_ae
#print axioms DotCM.gaussian_translated_source
