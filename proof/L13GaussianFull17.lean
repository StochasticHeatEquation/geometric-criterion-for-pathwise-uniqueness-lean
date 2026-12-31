import L13OriginalOrder17
import L25PastRows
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

/-- Order for the original B115 white mild fields, with the source measure
    presented as the actual density plus the list of atoms. -/
theorem gaussian_linear_order_measure (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hg : ScalarData P F T δ ρ) (hg' : ScalarData P F T δ' ρ')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p ∧ ρ ω p ≤ ρ' ω p)
    (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hνD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain δ')
    (hstart : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ᵐ ω ∂P, proper T δ I ω) (hs' : ∀ᵐ ω ∂P, proper T δ' J ω)
    (hi : OrderedImpulses P T I J)
    (hm : SourceEq P T ρ I R) (hm' : SourceEq P T ρ' J R')
    (hv : Group16Stop.Mild P F T (spatialDomain δ) (stableHeat δ) μ R 0 v
      (Group16Stop.white W (stableHeat δ) T b v))
    (hv' : Group16Stop.Mild P F T (spatialDomain δ') (stableHeat δ') ν R' 0 v'
      (Group16Stop.white W (stableHeat δ') T b' v')) :
    Fields P T δ δ' v v' ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P,
        0 ≤ AnalyticState δ (WalshLine.integral W T) μ R b 0 v f t ω ∧
        AnalyticState δ (WalshLine.integral W T) μ R b 0 v f t ω ≤
        AnalyticState δ' (WalshLine.integral W T) ν R' b' 0 v' f t ω :=
  original_order W hδ hδ' hsub hb hb' hsame (fun k => pastRows (frame k) W)
    hg hg' ho hμ hν hμD hνD hstart hs hs' hi hm hm' hv hv'

theorem gaussian_linear_positive_measure (W : WhiteNoise P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hg : ScalarData P F T δ ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμ : Measurable[F 0] μ) (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hs : ∀ᵐ ω ∂P, proper T δ I ω) (hm : SourceEq P T ρ I R)
    (hv : Group16Stop.Mild P F T (spatialDomain δ) (stableHeat δ) μ R 0 v
      (Group16Stop.white W (stableHeat δ) T b v)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P, 0 ≤ AnalyticState δ (WalshLine.integral W T) μ R b 0 v f t ω :=
  original_positive W hδ hb (fun k => pastRows (frame k) W) hg ho hμ hμD hs hm hv

/-- The physical source is constructed from the scalar density and the
    insertions, including simultaneous and zero-time insertions. -/
theorem gaussian_linear_order (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hg : ScalarData P F T δ ρ) (hg' : ScalarData P F T δ' ρ')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p ∧ ρ ω p ≤ ρ' ω p)
    (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hνD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain δ')
    (hstart : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ᵐ ω ∂P, proper T δ I ω) (hs' : ∀ᵐ ω ∂P, proper T δ' J ω)
    (hi : OrderedImpulses P T I J)
    (hv : Group16Stop.Mild P F T (spatialDomain δ) (stableHeat δ) μ (asSource T ρ I) 0 v
      (Group16Stop.white W (stableHeat δ) T b v))
    (hv' : Group16Stop.Mild P F T (spatialDomain δ') (stableHeat δ') ν (asSource T ρ' J) 0 v'
      (Group16Stop.white W (stableHeat δ') T b' v')) :
    Fields P T δ δ' v v' ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P,
        0 ≤ AnalyticState δ (WalshLine.integral W T) μ (asSource T ρ I) b 0 v f t ω ∧
        AnalyticState δ (WalshLine.integral W T) μ (asSource T ρ I) b 0 v f t ω ≤
        AnalyticState δ' (WalshLine.integral W T) ν (asSource T ρ' J) b' 0 v' f t ω :=
  gaussian_linear_order_measure W hδ hδ' hsub hb hb' hsame hg hg' ho hμ hν hμD hνD
    hstart hs hs' hi (asSource_eq hg I) (asSource_eq hg' J) hv hv'

theorem gaussian_linear_positive (W : WhiteNoise P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hg : ScalarData P F T δ ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμ : Measurable[F 0] μ) (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hs : ∀ᵐ ω ∂P, proper T δ I ω)
    (hv : Group16Stop.Mild P F T (spatialDomain δ) (stableHeat δ) μ (asSource T ρ I) 0 v
      (Group16Stop.white W (stableHeat δ) T b v)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P, 0 ≤ AnalyticState δ (WalshLine.integral W T) μ (asSource T ρ I) b 0 v f t ω :=
  gaussian_linear_positive_measure W hδ hb hg ho hμ hμD hs (asSource_eq hg I) hv

end Bridge
end OrderChain.StabilityB
#check @OrderChain.StabilityB.Bridge.gaussian_linear_order_measure
#print axioms OrderChain.StabilityB.Bridge.gaussian_linear_order_measure
#check @OrderChain.StabilityB.Bridge.gaussian_linear_positive_measure
#print axioms OrderChain.StabilityB.Bridge.gaussian_linear_positive_measure
#check @OrderChain.StabilityB.Bridge.gaussian_linear_order
#print axioms OrderChain.StabilityB.Bridge.gaussian_linear_order
#check @OrderChain.StabilityB.Bridge.gaussian_linear_positive
#print axioms OrderChain.StabilityB.Bridge.gaussian_linear_positive
