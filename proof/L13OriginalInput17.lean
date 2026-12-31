import L13OnlyPast17
import L13Emit17
import L13Payoff17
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

/-- The exact measure formula. No stochastic or solution data occur here. -/
def SourceEq (P : Measure Ω) (T : ℝ≥0) (ρ : Ω → Plane → ℝ) (I : Inserts F n)
    (R : Source Ω) : Prop :=
  ∀ᵐ ω ∂P, (R ω).toMeasure = combined T (ρ ω) I ω

lemma source_finite (hm : Integrable ξ (Clock.spaceTime T)) (I : Inserts F n) (ω : Ω) :
    IsFiniteMeasure (combined T ξ I ω) := by
  have h : (∫⁻ p, ENNReal.ofReal (ξ p) ∂Clock.spaceTime T) ≠ ∞ :=
    ne_top_of_le_ne_top (hasFiniteIntegral_iff_eNorm.mp hm.2).ne (lintegral_mono fun p => by
      calc
        ENNReal.ofReal (ξ p) ≤ ENNReal.ofReal ‖ξ p‖ :=
          ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using le_abs_self (ξ p))
        _ = ‖‖ξ p‖‖ₑ := (Real.enorm_of_nonneg (norm_nonneg _)).symm
        _ = ‖ξ p‖ₑ := enorm_norm _)
  haveI := isFiniteMeasure_withDensity h
  unfold combined byDensity pointMass
  infer_instance

open Classical in
def asSource (T : ℝ≥0) (ρ : Ω → Plane → ℝ) (I : Inserts F n) : Source Ω := fun ω =>
  if h : IsFiniteMeasure (combined T (ρ ω) I ω) then (⟨combined T (ρ ω) I ω,h⟩ : FiniteMeasure Loc) else (0:FiniteMeasure Loc)

lemma asSource_eq (hg : ScalarData P F T δ ρ) (I : Inserts F n) :
    SourceEq P T ρ I (asSource T ρ I) := by
  filter_upwards [hg.mass] with ω h
  have he : asSource T ρ I ω =
      (⟨combined T (ρ ω) I ω,source_finite h I ω⟩ : FiniteMeasure Loc) := by
    unfold asSource
    exact dite_eq_left (source_finite h I ω)
  rw [he]
  rfl

theorem mild_physical (W : WhiteNoise P F) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L)
    (hg : ScalarData P F T δ ρ) (hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hi : ∀ᵐ ω ∂P, proper T δ I ω) (hR : SourceEq P T ρ I R)
    (hv : Group16Stop.Mild P F T (spatialDomain δ) (stableHeat δ) μ R 0 v
      (Group16Stop.white W (stableHeat δ) T b v)) :
    Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v
      (fun ω p => duhamelScalar δ (ρ ω) p +
        (Spread.early hδ p ((0:ℝ≥0):Impulse.Time) (μ ω) + raw hδ I ω p)) := by
  have hm : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v
      (input (stableHeat δ) (spatialDomain δ) T μ R) := mild_iff.mp (original_mild hb hv)
  refine ⟨hm.1,?_⟩
  filter_upwards [hm.2,hg.off,hp,hμD,hi,hR] with ω hw hd hp' hμ hI he
  have hj : Measurable (ρ ω) := hg.joint.comp (measurable_const.prodMk measurable_id)
  have hi' := initial_rows hδ T hμ
  have hs := combined_rows hδ hI hj hp' hd he
  rw [strip_eq (spatialDomain_meas δ)] at hw ⊢
  filter_upwards [hw,ae_restrict_of_ae hi',ae_restrict_of_ae hs] with p hx ha hb'
  unfold input at hx
  rw [hx,ha,hb']
  abel

theorem read_physical (B : Integral P F T) (hδ : ValidDomain δ)
    (hg : ScalarData P F T δ ρ) (hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hi : ∀ᵐ ω ∂P, proper T δ I ω) (hR : SourceEq P T ρ I R)
    (b v : ScalarField Ω) (ht : t ≤ T) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M) :
    AnalyticState δ B μ R b 0 v f t =ᵐ[P] value B hδ μ ρ I b v t f := by
  filter_upwards [hg.off,hp,hμD,hi,hR] with ω hd hp' hμ hI he
  have hj : Measurable (ρ ω) := hg.joint.comp (measurable_const.prodMk measurable_id)
  have ha := payoff_src hδ hI hj hp' hd he ht hf hb
  unfold AnalyticState value
  rw [ha,Measure.restrict_eq_self_of_ae_mem hμ]
  simp only [slice,Pi.zero_apply,zero_mul,mul_zero,integral_zero,add_zero]
  abel

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.mild_physical
#print axioms OrderChain.StabilityB.Bridge.read_physical
