import CriticalDynamicsV8

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw realizedHeat)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17
open Unified.DotTakeover.BoxTail (Kbox SpectralExtension)
open SHEClosed.Actual.Regularity

universe w z v q

set_option maxHeartbeats 1100000

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {K : Law} {Φ : FM → ℝ}

def wider (D l m : ℝ) (ν : FM) : ℝ :=
  Physical.moment ν D ^ l * (1 + Physical.moment ν 1) ^ (-m)

/-- A finite-test neighbourhood of δ₀, including the wide reading.
The tolerances of distinct tests need not agree. -/
def testsAtPoint {n : ℕ} (f : Fin n → ℝ → ℝ) (δ : Fin n → ℝ) (ε : ℝ) : Set FM :=
  {ν | |Physical.moment ν 128 - Physical.moment point 128| < ε ∧
    ∀ i, |(∫ x, f i x ∂(ν : Measure ℝ)) - f i 0| < δ i}

/-- The strict spectral conclusions in spectral.tex on the actual physical
kernel. This is a proposition, with no postulate of its existence. The norm
omits zero. The eigenrelation and weights are on *all* finite states. -/
structure Witness (K : Law) (k σ : ℝ) (Φ : FM → ℝ) : Prop where
  range : σ ∈ Ioo (0:ℝ) (1/2)
  measurable : Measurable Φ
  nonneg : ∀ ν, 0 ≤ Φ ν
  zero : Φ 0 = 0
  norm : HasWeightedNorm Physical.V (fun x => Φ x.val) 1
  positive : Physical.positiveBoxes Φ
  eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν, unitQ K k b Φ ν = b^σ * Φ ν
  main : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
    unitQ K k b (wide 128) ν ≤ C*b^σ*wide 128 ν
  hit : ∃ C : ℝ, 0 < C ∧ ∀ ν, Physical.HOne K ν ≤ C*wide 128 ν
  probe : ProbeBounds K k σ
  family : ∀ D : ℝ, 128 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
    unitQ K k b (wider D l m) ν ≤ C * b^σ * (wide 128 ν + wider D l m ν)
  extension : SpectralExtension Φ
  holder : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ Physical.spectralHolder Φ C θ
  access : ∀ A : ℝ, 0 < A → (Kbox A).Nonempty →
    ∀ c ∈ Ioo (0:ℝ) (1/16), ∀ (n : ℕ) (f : Fin n → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, HasCompactSupport (f i)) →
    ∀ δ : Fin n → ℝ, (∀ i, 0 < δ i) → ∀ ε : ℝ, 0 < ε →
    ∃ p : ℝ, 0 < p ∧ ∀ ν ∈ Kbox A,
      p ≤ (Physical.full K k c ν).real (testsAtPoint f δ ε)
  hit_positive : Physical.positiveBoxes (Physical.HOne K)
  drift : ∃ (n : ℕ) (M : ℝ), 0 < n ∧ 0 < M ∧ ∀ ν ∉ Kbox M,
    let b := (1/2:ℝ)^n
    unitQ K k b (wide 128) ν ≤ b^(3/2:ℝ) * wide 128 ν
  square : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Icc (1/2:ℝ) 1, ∀ ν,
    (∫⁻ ξ, ENNReal.ofReal (Φ ξ ^ 2) ∂Physical.full K k b ν) ≤
      ENNReal.ofReal (C * wide 128 ν ^ 2)

/-- The existence and deterministic conditional transition clauses are
already available for the physical law (actual_exists and realization).
This is the outstanding spectral conclusion at those laws. -/
def Spectral (α γ : ℝ) : Prop :=
  ∀ K : Law, actualLaw.{z} K α γ → ∃ σ Φ, Witness K (powerIndex α γ) σ Φ

/-- Literal common-noise local error. The bound is uniform before the
choice of the two starts, including zero, and before h, s, x. -/
def LocalError (α γ : ℝ) (Φ : FM → ℝ) (σ : ℝ) : Prop :=
  let k := powerIndex α γ
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    (d : Driver Q G α) {ν ξ : FM} {A B : Paths.Process S} {f g : Paths.Field S},
    Driven d γ ν A f → Driven d γ ξ B g →
    ∀ h ∈ Ioc (0:ℝ) 1, ∀ s x : ℝ, 400*h < s → ∀ᵐ o ∂Q,
      let D := zoomLoss Q G Φ A B k σ h (s+2*h) x o
      let E := Q[rawError A B f g s h k x | G (s-400*h).toNNReal] o
      0 ≤ D ∧ max E 0 ≤ ε * (startWeight A k h s x o + startWeight B k h s x o) + C * D

/-- The full integrated-error conclusion for all nonzero common starts. -/
def Integrated (α γ σ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    (d : Driver Q G α) {A B : Paths.Process S} {f g : Paths.Field S},
    Driven d γ μ A f → Driven d γ μ B g →
    IntegratedError Q G A B f g (powerIndex α γ) σ

/-- The witness is shared with the spectral proposition throughout. -/
def IntegratedLemma (α γ : ℝ) : Prop :=
  ∀ K : Law, actualLaw.{z} K α γ →
    ∀ σ Φ, Witness K (powerIndex α γ) σ Φ → Integrated.{w} α γ σ

def LocalLemma (α γ : ℝ) : Prop :=
  ∀ K : Law, actualLaw.{z} K α γ →
    ∀ σ Φ, Witness K (powerIndex α γ) σ Φ → LocalError.{w} α γ Φ σ

/-- With the exact integrated-error estimate at the return exponent,
there is no remaining spectral input. -/
theorem unique_of_integrated (threshold : 1 ≤ powerIndex α γ + ρ)
    (small : Integrated.{w} α γ ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ := by
  intro μ hμ S mS Q p G r c d A B f g x y
  exact critical_pair hμ x y threshold (small μ hμ d x y)

/-- This version also accepts just the probe clause at the same exponent
as the integrated-error statement, without constructing a strict spectrum. -/
theorem unique_of_probe (law : actualLaw.{z} K α γ)
    (probe : ProbeBounds K (powerIndex α γ) σ) (small : Integrated.{w} α γ σ)
    (ret : ReturnExponent.{v} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ := by
  rw [identify law ret probe] at threshold
  exact unique_of_integrated threshold small

/-- The original V8 critical-proof, conditional only on the preceding
spectral and integrated-error statements. The boundary hypothesis is retained
as in the paper. The argument itself only needs the return exponent. -/
theorem critical (ha : Admissible α γ)
    (spec : Spectral.{z} α γ) (integrated : IntegratedLemma.{w,z} α γ)
    (_range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} α γ ρ)
    (_boundary : BoundaryExponent.{q} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ := by
  obtain ⟨K,law⟩ := actual_exists.{z} ha
  obtain ⟨σ,Φ,h⟩ := spec K law
  exact unique_of_probe law h.probe (integrated K law σ Φ h) ret threshold

end CriticalGeometry.V8Critical
