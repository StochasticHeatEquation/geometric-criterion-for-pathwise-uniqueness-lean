import SheTheorem.LocalIntegral
import SheTheorem.PredictableRead
import Unified.Paths
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Gaussian branch of Definition 1.1. Standard white noise comes from
SheTheorem. The factor √2 multiplies its local integral exactly once. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def driver (W : WhiteNoise P F) (A : NoiseSet) (ω : Ω) : ℝ :=
  Real.sqrt 2 * W.value A ω

/-- The Gram formula includes cross terms of overlapping sets. -/
theorem driver_secondMoment (W : WhiteNoise P F) {n : ℕ} (A : Fin n → NoiseSet)
    (c : Fin n → ℝ) :
    MemLp (fun ω => ∑ i, c i * driver W (A i) ω) 2 P ∧
    (∫ ω, (∑ i, c i * driver W (A i) ω) ^ 2 ∂P) =
      2 * ∑ i, ∑ j, c i * c j * volume.real ((A i).carrier ∩ (A j).carrier) := by
  have h (ω : Ω) : (∑ i, c i * driver W (A i) ω) =
      Real.sqrt 2 * ∑ i, c i * W.value (A i) ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [h]
  obtain ⟨hm, he⟩ := W.sum_secondMoment A c
  refine ⟨hm.const_mul _, ?_⟩
  simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_const_mul, he]

def integrand (γ : ℝ) (u : Paths.Field Ω) (φ : ℝ≥0 × ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  φ (s, y) * (u s ω y : ℝ) ^ γ

/-- Jointly Borel time-dependent deterministic tests are allowed here.
Local square integrability remains a separate question. -/
theorem predictable_integrand {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ) :
    PredictableField F (integrand γ u φ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  exact (hφ.comp (ht.prodMk measurable_snd)).mul
    ((NNReal.continuous_coe.measurable.comp h).pow_const γ)

open scoped ContDiff in
def IsTest (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

def pair (μ : FiniteMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ y, f y ∂(μ : Measure ℝ)

def drift (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  pair (X s.toNNReal ω) (deriv (deriv f))

variable [F.IsRightContinuous] [F.IsComplete P]

/-- For one fixed test the equation holds on a single event for all times. -/
def WeakIdentity (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (hu : Paths.PredictableField F.predictable u)
    (f : ℝ → ℝ) (hf : IsTest f) : Prop :=
  let H := integrand γ u (fun p => f p.2)
  let hH : PredictableField F H :=
    predictable_integrand hu γ (hf.1.continuous.measurable.comp measurable_snd)
  Integrable f (μ : Measure ℝ) ∧
  ∃ hL : LocallySquareIntegrable P H, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Integrable f (X t ω : Measure ℝ) ∧
    Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
    IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
    pair (X t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
      + Real.sqrt 2 * localIntegral W hH hL t ω

/-- The theorem's Gaussian parameter and initial-data range. No initial density is supplied. -/
structure Solution (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / (2 : ℝ) ≤ γ ∧ γ < 1
  nonzero : μ ≠ 0
  paths : Paths.PathData P F 2 μ X u
  equation : ∀ f, ∀ hf : IsTest f, WeakIdentity W γ μ X u paths.predictable f hf

universe w

/-- Both solutions use the same filtration, standard random measure and initial state. -/
def PathwiseUnique (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
    {X Y : Paths.Process S} {u v : Paths.Field S},
    Solution W γ μ X u → Solution W γ μ Y v → ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω

end Unified.Gaussian
