import Unified.Theory05.ShiftLocal
import Unified.Gaussian

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Unified
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem paths (hQ : Q ≪ P) (hp : Paths.PathData P F 2 μ X u) :
    Paths.PathData Q F 2 μ X u := by
  refine ⟨hp.adapted,hp.initial.filter_mono hQ.ae_le,hp.cadlag.filter_mono hQ.ae_le,
    fun h => (hp.gaussian h).filter_mono hQ.ae_le,hp.predictable,?_,?_⟩
  · let ν := volume.restrict (Ioi (0:ℝ))
    exact hp.leftDensity.filter_mono (hQ.prod (Measure.AbsolutelyContinuous.refl ν)).ae_le
  intro t ht
  obtain ⟨v,hm,hv⟩ := hp.fixed t ht
  exact ⟨v,hm,hv.filter_mono hQ.ae_le⟩

def extra (A : ℝ → ℝ) (u : Paths.Field Ω) (N : ℝ) (δ : ℝ≥0)
    (f : ℝ → ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  if z.1 ∈ Ioc 0 (δ:ℝ) ∧ (u z.1.toNNReal ω z.2 : ℝ) ≤ N then
    f z.2 * (A z.2 * (u z.1.toNNReal ω z.2 : ℝ) / (δ:ℝ)) else 0

omit m in
theorem extra_eq (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (δ : ℝ≥0)
    (f : ℝ → ℝ) (ω : Ω) :
    extra A u N δ f ω = fun z =>
      Real.sqrt 2 * (readAt (Gaussian.integrand γ u (fun p => f p.2)) ω z *
        readAt (kernel A u γ N δ) ω z) := by
  funext z
  rw [extra,← Noise.drift_pair A u γ N δ f ω z]
  simp only [Gaussian.integrand,readAt]
  ring

variable [F.IsRightContinuous] [F.IsComplete Q]

/-- The original Gaussian weak identity with the finite-variation term
from the control. The exceptional event may depend on the test only. -/
def Tilted (V : WhiteNoise Q F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (hu : Paths.PredictableField F.predictable u)
    (A : ℝ → ℝ) (N : ℝ) (δ : ℝ≥0) (f : ℝ → ℝ) (hf : Gaussian.IsTest f) : Prop :=
  let H := Gaussian.integrand γ u (fun p => f p.2)
  let ph : PredictableField F H :=
    Gaussian.predictable_integrand hu γ (hf.1.continuous.measurable.comp measurable_snd)
  Integrable f (μ : Measure ℝ) ∧
  ∃ lq : LocallySquareIntegrable Q H, ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
    Integrable f (X t ω : Measure ℝ) ∧
    Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
    IntegrableOn (Gaussian.drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
    Integrable (extra A u N δ f ω) (slab t) ∧
    Gaussian.pair (X t ω) f = Gaussian.pair μ f +
      (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), Gaussian.drift X f ω s) +
      Real.sqrt 2 * localIntegral V ph lq t ω + ∫ z, extra A u N δ f ω z ∂slab t

variable [F.IsComplete P] (W : WhiteNoise P F) (V : WhiteNoise Q F)
  {A : ℝ → ℝ} {N : ℝ} {δ : ℝ≥0}

theorem weak (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W (kernel A u γ N δ))
    (ha : Continuous A) (hs : HasCompactSupport A)
    (sol : Gaussian.Solution W γ μ X u) (f : ℝ → ℝ) (hf : Gaussian.IsTest f) :
    Tilted V γ μ X u sol.paths.predictable A N δ f hf := by
  let H := Gaussian.integrand γ u (fun p => f p.2)
  have ph : PredictableField F H :=
    Gaussian.predictable_integrand sol.paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨hi,lh,he⟩ := sol.equation f hf
  have pk := kernel_pred ha.measurable sol.paths.predictable γ N δ
  have lk := kernel_local P ha hs u sol.admissible.2.le N δ
  have hshift := (local_shift W V reg hQ hv pk lk ph lh).2.2
  let lq : LocallySquareIntegrable Q H := fun t => (lh t).filter_mono hQ.ae_le
  refine ⟨hi,lq,?_⟩
  filter_upwards [hshift,he.filter_mono hQ.ae_le] with ω h1 h2 t
  obtain ⟨h3,h4,h5,h6⟩ := h2 t
  obtain ⟨h7,h8⟩ := h1.2 t
  refine ⟨h3,h4,h5,?_,?_⟩
  · rw [extra_eq A u γ]
    exact h7.const_mul _
  rw [h6,h8,extra_eq A u γ,integral_const_mul,cov,mul_add,← add_assoc]

end Shift
end Theory05.Walsh
