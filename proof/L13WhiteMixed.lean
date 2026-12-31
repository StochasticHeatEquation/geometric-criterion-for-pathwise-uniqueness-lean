import L13WhiteTransfer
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


theorem white_mixed_order (W : WhiteNoise P F)
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hc : ∀ k, DensityComparison (SpatialInput.sequence W T k) hδ hδ' b b')
    (hg : DensityData P F T hδ g y) (hg' : DensityData P F T hδ' g' y')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ g' ω r)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v (fun ω p => y ω p + raw hδ I ω p))
    (hv' : Driven (WalshLine.integral W T) (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => y' ω p + raw hδ' J ω p)) :
    Fields P T δ δ' v v' ∧ Tests P T
      (fun t {_f} h₂ => mixed (WalshLine.integral W T) hδ g I b v t h₂)
      (fun t {_f} h₂ => mixed (WalshLine.integral W T) hδ' g' J b' v' t h₂) := by
  have ha := (WalshLine.spec W T).adapt
  have hB := SpatialInput.sequence_spec W T
  choose U hU using fun k => hv.replace ha (hB k).adapt hb
  choose U' hU' using fun k => hv'.replace ha (hB k).adapt hb'
  have h k := mixed_order _ (hB k).adapt hδ hδ' hsub hb hb' (hc k) hg hg' ho hs hs' hi
    (hU k) (hU' k)
  refine ⟨transfer_fields hB Smooth.strong (spatialDomain_meas _) (spatialDomain_meas _)
    hsub hb hb' hsame hU hU' hv hv' (fun k => (h k).1),?_⟩
  intro t ht f M hf hm hp h₂
  exact transfer_read hB Smooth.strong (domProof δ hδ) (domProof δ' hδ')
    (spatialDomain_meas _) (spatialDomain_meas _) hsub hb hb' hsame hU hU' hv hv' hf hm hp ht
    (q:=fun ω => ordinary hδ g t h₂ ω + echo δ I ω t f)
    (q':=fun ω => ordinary hδ' g' t h₂ ω + echo δ' J ω t f)
    (fun k => (h k).2 t ht f M hf hm hp h₂)

end OrderChain.StabilityB
#check OrderChain.StabilityB.white_mixed_order
#print axioms OrderChain.StabilityB.white_mixed_order
