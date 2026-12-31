import L13CapRows15
import L13PastRows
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

lemma local_rows (hR : PastRows a W) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L) (hv : Group16Stop.FieldL2 P F T v)
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) (h₂ : MemLp f 2 volume) :
    let B := SpatialInput.integral a W T
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      ⟪h₂.toLp _,canon (Past.field B (stableHeat δ) b v) r.toNNReal ω⟫ =
        B.scalar (testField (spatialDomain δ) (analyticRows δ hδ) f r.toNNReal b v) r.toNNReal ω := by
  intro B
  have ha : ScalarAdapted B := (SpatialInput.spec a W T).adapt
  have hh (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P, layer T v n ω = T →
      ⟪h₂.toLp _,canon (Past.field B (stableHeat δ) b v) r.toNNReal ω⟫ =
        B.scalar (testField (spatialDomain δ) (analyticRows δ hδ) f r.toNNReal b v) r.toNNReal ω := by
    let σ := layer T v n
    have hs := layer_stop hv n
    have ht : ∀ᵐ ω ∂P, σ ω ≤ T := ae_of_all _ fun ω => cut_le _ _ _ _
    have hu := hv.stopped (zero_field P F T) hs
    filter_upwards [hR T δ hδ L b _ hb hu (layer_finite hv n) f M hf hm h₂,
      past_layer B ha (stableHeat δ) hb hv hs ht,ae_restrict_mem measurableSet_Ioc] with r hr h' h
    have ht' := Real.toNNReal_le_iff_le_coe.mpr h.2
    filter_upwards [hr,h',scalar_layer B (domProof δ hδ) (spatialDomain_meas δ)
      hf hm hb hv hs ht'] with ω h₁ h₂' h₃ hω
    rw [h₂' hω,← h₃ hω]
    exact h₁
  filter_upwards [ae_all_iff.mpr hh] with r hr
  filter_upwards [ae_all_iff.mpr hr,layer_cover hv] with ω hw h
  obtain ⟨n,hn⟩ := h
  exact hw n hn

theorem read_rows (hR : PastRows a W)
    (hb : Multiplier F (spatialDomain δ) b L) (hv : Group16Stop.FieldL2 P F T v)
    (hr : Reads a W T hδ b v Y) :
    let B := SpatialInput.integral a W T
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      Y r.toNNReal ω = canon (Past.field B (stableHeat δ) b v) r.toNNReal ω := by
  intro B
  let Z := canon (Past.field B (stableHeat δ) b v)
  have hh (n : ℕ) (i : Fin (frame n).width) :
      ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      ⟪(frame n).v i,Y r.toNNReal ω⟫ = ⟪(frame n).v i,Z r.toNNReal ω⟫ := by
    obtain ⟨C,_,hc⟩ := (frame n).uniform
    have he : ((frame n).mem i).toLp _ = (frame n).v i :=
      Lp.ext (((frame n).mem i).coeFn_toLp.trans ((frame n).rep i).symm)
    have hm : ∀ z, ‖(frame n).e i z‖ ≤ C :=
      fun z => by simpa only [Real.norm_eq_abs] using hc i z
    filter_upwards [local_rows hR hδ hb hv ((frame n).meas i) hm ((frame n).mem i),
      ae_restrict_mem measurableSet_Ioc] with r h₁ h
    have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr h.2
    filter_upwards [h₁,hr _ ht _ _ ((frame n).meas i) hm ((frame n).mem i)] with ω h₃ h₂
    rw [←he]
    exact h₂.trans h₃.symm
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hh n)] with r h
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with ω he
  apply tendsto_nhds_unique (strong (Y r.toNNReal ω))
  refine (strong (Z r.toNNReal ω)).congr' (Eventually.of_forall fun n => ?_)
  simp only [(frame n).expansion]
  exact Finset.sum_congr rfl fun i _ => by rw [he n i]

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.read_rows
