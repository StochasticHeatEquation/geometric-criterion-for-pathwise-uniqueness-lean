import L13Identification
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open Unified.LinearInputs16.Unique
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

variable {x x' : Ω → H} {g g' : Ω → ℝ → H} {y y' : Ω → Plane → ℝ}

variable {W : WhiteNoise P F} {Q : Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}

open OrderChain.Analytic (mask)
open AnyRank.Caps (Density HasVersion source_version)

variable {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}
    {K : Rows A}


open OrderChain.Borel (trunc trunc_meas trunc_le trunc_event trunc_mem row_limit)
open OrderChain.Spread (obs dual)
variable {s : ℝ≥0}

open AnyRank.Caps.Channel (Direct onWhite spatialProfile direct_at_time direct_space_time)
open OrderChain.Smooth (Frame)
variable {a : Frame} {c : ScalarField Ω} {X Y : ℝ≥0 → Ω → H}

namespace Bridge
open AnyRank.Caps (asRow Inputs RepresentsInput)
open AnyRank.Refinement (Ito Time)
open AnyRank (represents)
open OrderChain.Coordinate (inc slab)
open OrderChain.SpatialInput (project)
variable {U₀ : Set ℝ} {L₀ : ℝ}

/-- A single predictable L² coefficient against one coordinate of the actual W. -/
def RandomStep (a : Frame) (W : WhiteNoise P F) : Prop :=
  ∀ (i : Fin a.width) (s t : ℝ≥0), s ≤ t → ∀ d : Ω → ℝ,
    Measurable[F s] d → MemLp d 2 P →
    ∃ z : (elementarySubspace P F).topologicalClosure,
      (z.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
        (fun p => d p.2.1 * zeroExtendField (slab a i s t) p) ∧
      ⇑(closureIntegral W z) =ᵐ[P] (fun ω => d ω * inc a W i s t ω)

/-- The closure is on the same white noise. Nested a.e. is intentional,
    since L²(time,L²(Ω,H)) is not represented by a canonical joint version. -/
def GraphRead (a : Frame) (W : WhiteNoise P F) : Prop :=
  ∀ (t : ℝ≥0) (c : Fin a.width → Time P) (Y : Ω → H),
    Ito (spatialProfile a) (onWhite a W) 0 t c Y → ∀ h : H,
    ∃ z : (elementarySubspace P F).topologicalClosure,
      (∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
        z.val (r,ω,y) = ∑ i, ⟪h,c i r ω⟫ * a.e i y) ∧
      ⇑(closureIntegral W z) =ᵐ[P] (fun ω => ⟪h,Y ω⟫)

/-- Actual stopped heat integrands are limits of common-partition adapted steps. -/
def HeatInputs (a : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m) : Prop :=
  ∀ (T : ℝ≥0) (δ : Domain) (hδ : ValidDomain δ) (U : Set ℝ) (L : ℝ)
    (b v : ScalarField Ω) (X : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) (n : ℕ),
    Multiplier F U b L → Group16Stop.FieldL2 P F T v → represents P T X v →
    IsStoppingTime F (liftTime σ) → (∀ ω, liftTime σ ω ≤ energyStop v n ω) →
    ∀ t, t ≤ T → ∃ c : Fin a.width → Time P,
      RepresentsInput (R:=spatialProfile a) hδ (stopField (liftTime σ) b) X 0 t c ∧
      Inputs (R:=spatialProfile a) F t c

/-- One fixed spatial test, for a.e. time, with only a global L² assumption
    on the input. L13 applies the result after stopping, and then delocalizes. -/
def VectorRows (a : Frame) (W : WhiteNoise P F) : Prop :=
  ∀ (T : ℝ≥0) (δ : Domain) (hδ : ValidDomain δ) (L : ℝ) (b v : ScalarField Ω),
    Multiplier F (spatialDomain δ) b L → Group16Stop.FieldL2 P F T v →
    (∫⁻ ω, ∫⁻ p, ‖slice v ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞ →
    ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
    ∀ hf : MemLp f 2 volume,
    let B := SpatialInput.integral a W T
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      ⟪hf.toLp _,asRow (fun y => B.vector (drive (stableHeat δ) T b v) T ω (r,y))⟫ =
        B.scalar (testField (spatialDomain δ) (analyticRows δ hδ) f r.toNNReal b v) r.toNNReal ω

/-- Equality of the finite-rank analytic coefficients, not equality of the
    stochastic integrals. The two multipliers coincide on the smaller domain. -/
def CoordinatePair (a : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m) : Prop :=
  ∀ (T : ℝ≥0) (δ : Domain) (hδ : ValidDomain δ) (U : Set ℝ) (L L₀ : ℝ)
    (b c v : ScalarField Ω) (X : ℝ≥0 → Ω → H),
    Multiplier F (spatialDomain δ) b L → Multiplier F U c L₀ →
    (∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z) →
    Group16Stop.FieldL2 P F T v → represents P T X (onD (spatialDomain δ) v) →
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
    ∀ hf : MemLp f 2 volume,
      ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
        (∑ i, ⟪hf.toLp _,AnyRank.Innovations.integrand (spatialProfile a) (domProof δ hδ)
          c X 0 t i r ω⟫ * a.e i y) =
        Real.sqrt 2 * zeroExtendField (timeWindow 0 t
          (project a (testField (spatialDomain δ) (analyticRows δ hδ) f t b v))) (r,ω,y)

end Bridge
end OrderChain.StabilityB
#print OrderChain.StabilityB.Bridge.RandomStep
#print OrderChain.StabilityB.Bridge.GraphRead
#print OrderChain.StabilityB.Bridge.HeatInputs
#print OrderChain.StabilityB.Bridge.VectorRows
#print OrderChain.StabilityB.Bridge.CoordinatePair
