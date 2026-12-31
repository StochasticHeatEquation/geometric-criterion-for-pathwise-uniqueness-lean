import L13ScalarHeat16
import L13DensityRows16
import OrderTerminal
import L13CoordinatePair5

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

lemma scalar_data (hδ : ValidDomain δ) (h : ScalarData P F T δ ρ) :
    DensityData P F T hδ (densityRow ρ) (fun ω => duhamelScalar δ (ρ ω)) := by
  have hj := density_joint h
  have ha := density_adapted h
  have hs := density_square h
  have hr := density_rep h
  refine ⟨hj,ha,density_support h,hs,source_version hj ha hs,?_,?_⟩
  · filter_upwards [h.mass,hr] with ω hm he
    exact ⟨ρ ω,hm,he⟩
  filter_upwards [hs,hr] with ω hw he
  have hm : Measurable (ρ ω) := h.joint.comp (measurable_const.prodMk measurable_id)
  exact ⟨(duhamelScalar_meas δ hm).aestronglyMeasurable,duhamel_rows hδ hm hw he⟩

def value (B : Integral P F T) (hδ : ValidDomain δ) (μ : Start Ω) (ρ : Ω → Plane → ℝ)
    (I : Inserts F n) (b v : ScalarField Ω) (t : ℝ≥0) (f : ℝ → ℝ) (ω : Ω) :=
  stripPair hδ (ρ ω) t f + ((∫ z, stableTest δ t f (0,z) ∂(μ ω).toMeasure) + echo δ I ω t f) +
  B.scalar (fun s ω z => stableTest δ t f (s,z) * (b s ω z * v s ω z)) t ω

theorem scalar_value (B : Integral P F T) (hδ : ValidDomain δ) (μ : Start Ω)
    (h : ScalarData P F T δ ρ) (I : Inserts F n) (b v : ScalarField Ω)
    (ht : t ≤ T) (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    value B hδ μ ρ I b v t f =ᵐ[P] physicalState B δ μ (densityRow ρ) I b v t f := by
  filter_upwards [h.mass,density_rep h] with ω hw hr
  have he := stripPair_eq (g:=densityRow ρ) (ω:=ω) hδ (hw.mono_measure (time_mono ht))
    (ae_mono (OrderChain.StabilityB.time_le ht) hr) hf hm
  rw [value,physicalState,forcingState,he]

theorem scalar_order (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hG : ∀ k, GraphRead (frame k) W)
    (hI : ∀ k, HeatInputs (frame k) P F) (hR : ∀ k, PastRows (frame k) W)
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
        value (WalshLine.integral W T) hδ' ν ρ' J b' v' t f ω := by
  have H := white_borel W hδ hδ' hsub hb hb' hsame hG (fun k => coordinatePair (frame k) P F) hI hR
    (scalar_data hδ hg) (scalar_data hδ' hg') (density_order hg hg' ho)
    hμ hν hμD hνD hstart hs hs' hi hv hv'
  refine ⟨H.1,?_⟩
  intro t ht f M hf hm hp
  filter_upwards [H.2 t ht f M hf hm hp,scalar_value (WalshLine.integral W T) hδ μ hg I b v ht hf hm,
    scalar_value (WalshLine.integral W T) hδ' ν hg' J b' v' ht hf hm] with ω hw he he'
  rw [he,he']
  exact hw

end Bridge
end OrderChain.StabilityB
#check OrderChain.StabilityB.Bridge.scalar_order
#print axioms OrderChain.StabilityB.Bridge.scalar_data
#print axioms OrderChain.StabilityB.Bridge.scalar_order
