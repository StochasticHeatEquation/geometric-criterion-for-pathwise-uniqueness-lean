import L13CombinedSource17
import L13Indicators17
import L13GraphOrder17
import MPHeatInputs
import PhysicalSources27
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

variable {k : Fin a.width → Time P} {Z : Ω → H}

open AnyRank.Caps (ito_of_inputs asRow_eq)
open OrderChain.Smooth (frame strong)
open OrderChain.Analytic (mask_ae)
variable {w : ScalarField Ω}

open AnyRank.Caps (residual drift drift_eq noise_zero)

open AnyRank.Caps (asRow_meas)
variable {ρ ρ' : Ω → Plane → ℝ} {ξ : Plane → ℝ} {ν : Start Ω}

variable {R' : Source Ω}

variable {ζ : FiniteMeasure ℝ} {κ : FiniteMeasure Loc}

theorem order_of_past (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hR : ∀ k, PastRows (frame k) W)
    (hg : ScalarData P F T δ ρ) (hg' : ScalarData P F T δ' ρ')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p ∧ ρ ω p ≤ ρ' ω p)
    (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hνD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain δ')
    (hstart : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v (fun ω p => duhamelScalar δ (ρ ω) p + (Spread.early hδ p ((0:ℝ≥0):Impulse.Time) (μ ω) + raw hδ I ω p)))
    (hv' : Driven (WalshLine.integral W T) (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => duhamelScalar δ' (ρ' ω) p + (Spread.early hδ' p ((0:ℝ≥0):Impulse.Time) (ν ω) + raw hδ' J ω p))) :
    Fields P T δ δ' v v' ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P,
        0 ≤ value (WalshLine.integral W T) hδ μ ρ I b v t f ω ∧
        value (WalshLine.integral W T) hδ μ ρ I b v t f ω ≤
        value (WalshLine.integral W T) hδ' ν ρ' J b' v' t f ω :=
  white_order_graph W hδ hδ' hsub hb hb' hsame (fun k => heatInputs (frame k) P F)
    hR hg hg' ho hμ hν hμD hνD hstart hs hs' hi hv hv'

theorem positive_of_past (W : WhiteNoise P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hR : ∀ k, PastRows (frame k) W)
    (hg : ScalarData P F T δ ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμ : Measurable[F 0] μ) (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v
      (fun ω p => duhamelScalar δ (ρ ω) p + (Spread.early hδ p ((0:ℝ≥0):Impulse.Time)
        (μ ω) + raw hδ I ω p))) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P, 0 ≤ value (WalshLine.integral W T) hδ μ ρ I b v t f ω :=
  white_positive_graph W hδ hb (fun k => heatInputs (frame k) P F) hR hg ho hμ hμD hs hv

end Bridge
end OrderChain.StabilityB
#check OrderChain.StabilityB.Bridge.order_of_past
#print axioms OrderChain.StabilityB.Bridge.order_of_past
#print axioms OrderChain.StabilityB.Bridge.positive_of_past
