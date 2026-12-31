import L13CombinedSource17
import L13Indicators17
import L13GraphOrder17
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

lemma emit_density {p : Plane} (hr : p.1 ∈ Ioo (0:ℝ) (T:ℝ))
    (hi : Integrable (fun q => ξ q * emit δ T (place q) p) (Clock.spaceTime T)) :
    (∫ q, ξ q * emit δ T (place q) p ∂Clock.spaceTime T) = duhamelScalar δ ξ p := by
  unfold Clock.spaceTime at *
  rw [integral_prod _ hi,duhamelScalar,← time_indicator hr.2.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases h : s < p.1
  · rw [indicator_of_mem (show s ∈ Ioo (0:ℝ) p.1 from ⟨hs.1,h⟩)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [emit,place,Real.coe_toNNReal _ hs.1.le,ite_eq_left (And.intro h hr.2)]
    rw [analyticKernel_symm δ _ z p.2,mul_comm]
  rw [indicator_of_notMem (show s ∉ Ioo (0:ℝ) p.1 from fun hs => h hs.2)]
  simp only [emit,place,Real.coe_toNNReal _ hs.1.le,h,false_and,ite_false,mul_zero,integral_zero]

lemma emit_insert (hδ : ValidDomain δ) {p : Plane} (hr : p.1 ∈ Ioo (0:ℝ) (T:ℝ))
    (j : Impulse.Time) (hj : j ≤ (T:Impulse.Time)) (ζ : FiniteMeasure ℝ) :
    (∫ z, emit δ T (j.untopA,z) p ∂ζ.toMeasure) = Spread.early hδ p j ζ := by
  have he : j < (p.1.toNNReal : Impulse.Time) ↔ (j.untopA:ℝ) < p.1 := by
    conv => lhs; lhs; rw [← finite_time hj]
    rw [WithTop.coe_lt_coe,Real.lt_toNNReal_iff_coe_lt]
  simp only [emit,hr.2,and_true,Spread.early,AddMonoidHom.coe_mk,ZeroHom.coe_mk,he,Spread.run]
  split_ifs <;> simp

theorem combined_rows (hδ : ValidDomain δ) {ω : Ω} (hi : proper T δ I ω)
    (hm : Measurable ξ) (hp : ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ξ p)
    (hd : ∀ᵐ p ∂Clock.spaceTime T, p.2 ∉ spatialDomain δ → ξ p = 0)
    (hκ : κ.toMeasure = combined T ξ I ω) :
    ∀ᵐ p ∂Clock.spaceTime T, Group16Stop.source (stableHeat δ) T (spatialDomain δ) κ p =
      duhamelScalar δ ξ p + raw hδ I ω p := by
  have hs : ∀ᵐ q ∂κ.toMeasure, q ∈ (univ : Set ℝ≥0) ×ˢ spatialDomain δ :=
    hκ.symm ▸ same_domain hm hd hi
  filter_upwards [ae_mono (Unified.LinearInputs16.time_le T) (atom_rows hδ T κ),time_open T]
    with p ha hr
  have hk : Measurable (fun q => emit δ T q p) :=
    (emit_meas δ T).comp (measurable_id.prodMk measurable_const)
  obtain ⟨he,hh⟩ := ha
  rw [hκ] at hh
  obtain ⟨hc,h⟩ := combined_read hm hp hk hh
  unfold Group16Stop.source
  rw [Measure.restrict_eq_self_of_ae_mem hs,he,hκ,h,emit_density hr hc,raw]
  congr 1
  exact Finset.sum_congr rfl fun i _ => emit_insert hδ hr _ (hi i).1 _

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.combined_rows
