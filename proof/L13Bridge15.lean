import L13MaskedRows
import L13LocalRows
import L13BorelPhysical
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

theorem path_rep (hR : PastRows a W) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L)
    (hx : StartData P F T hδ x d) (hg : DensityData P F T hδ g y)
    (hv : Driven (SpatialInput.integral a W T) (spatialDomain δ) (stableHeat δ)
      b v (fun ω p => d ω p + y ω p)) (hr : Reads a W T hδ b v Y) :
    represents P T (path hδ x g Y) (onD (spatialDomain δ) v) := by
  have hu := domain_maps (spatialDomain_meas δ) hv.1
  filter_upwards [masked_rows _ (SpatialInput.spec a W T).adapt hδ hb hx hg hv,
    read_rows hR hb hv.1 hr,canon_rep hu,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂ h₃ ht
  have ht' : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hp : 0 < r.toNNReal := Real.toNNReal_pos.mpr ht.1
  filter_upwards [h₁,h₂,h₃,reads_supported hr hb ht',hg.square] with ω he hy hu' hs hg'
  have h : AnyRank.Caps.Regular T (g ω) := hg'
  rw [← hy,map_add,map_add,hs,op_supported hδ hp,drift_supported hδ h ht'] at he
  rw [path,he]
  exact hu'

theorem identify (hG : GraphRead a W) (hC : CoordinatePair a P F) (hI : HeatInputs a P F)
    (hR : PastRows a W)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hc : Multiplier F U₀ c L₀) (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z) :
    Identified a W T hδ b c :=
  identified_of_path hG hC hI hδ hb hc hsame
    (fun _ _ _ _ _ _ hx hg hv hr => path_rep hR hδ hb hx hg hv hr)

theorem density (hG : GraphRead a W) (hC : CoordinatePair a P F) (hI : HeatInputs a P F)
    (hR : PastRows a W) (hδ : ValidDomain δ) (hδ' : ValidDomain δ')
    (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z) :
    DensityComparison (SpatialInput.integral a W T) hδ hδ' b b' :=
  density_of_identified hsub hb' (identify hG hC hI hR hδ hb hb' hsame)
    (identify hG hC hI hR hδ' hb' hb' (fun _ _ _ _ => rfl))

theorem white_borel (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hG : ∀ k, GraphRead (frame k) W) (hC : ∀ k, CoordinatePair (frame k) P F)
    (hI : ∀ k, HeatInputs (frame k) P F) (hR : ∀ k, PastRows (frame k) W)
    (hg : DensityData P F T hδ g y) (hg' : DensityData P F T hδ' g' y')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ g' ω r)
    (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hνD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain δ')
    (hstart : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v (fun ω p => y ω p + (Spread.early hδ p ((0:ℝ≥0):Impulse.Time) (μ ω) + raw hδ I ω p)))
    (hv' : Driven (WalshLine.integral W T) (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => y' ω p + (Spread.early hδ' p ((0:ℝ≥0):Impulse.Time) (ν ω) + raw hδ' J ω p))) :
    Fields P T δ δ' v v' ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P,
        0 ≤ physicalState (WalshLine.integral W T) δ μ g I b v t f ω ∧
        physicalState (WalshLine.integral W T) δ μ g I b v t f ω ≤
        physicalState (WalshLine.integral W T) δ' ν g' J b' v' t f ω :=
  white_borel_of_density W hδ hδ' hsub hb hb' hsame
    (fun k => density (hG k) (hC k) (hI k) (hR k) hδ hδ' hsub hb hb' hsame)
    hg hg' ho hμ hν hμD hνD hstart hs hs' hi hv hv'

end Bridge
end OrderChain.StabilityB
#check OrderChain.StabilityB.Bridge.white_borel
#print axioms OrderChain.StabilityB.Bridge.identify
#print axioms OrderChain.StabilityB.Bridge.density
#print axioms OrderChain.StabilityB.Bridge.white_borel
