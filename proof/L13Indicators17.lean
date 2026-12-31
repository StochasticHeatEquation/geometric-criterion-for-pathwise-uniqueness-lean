import L13AtomRows17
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

lemma time_open (T : ℝ≥0) : ∀ᵐ p ∂Clock.spaceTime T, p.1 ∈ Ioo (0:ℝ) (T:ℝ) := by
  rw [Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
    ((ae_restrict_mem measurableSet_Ioo).mono fun r h => ae_of_all _ fun _ => h)

lemma time_indicator {r : ℝ} (hr : r ≤ (T:ℝ)) (φ : ℝ → ℝ) :
    (∫ s in Ioc (0:ℝ) (T:ℝ), (Ioo (0:ℝ) r).indicator φ s) =
      ∫ s in Ioc (0:ℝ) r, φ s := by
  rw [integral_indicator measurableSet_Ioo]
  have hs : Ioo (0:ℝ) r ⊆ Ioc 0 (T:ℝ) := fun _ h => ⟨h.1,h.2.le.trans hr⟩
  rw [Measure.restrict_restrict_of_subset hs,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma closed_indicator {r : ℝ} (hr : r ≤ (T:ℝ)) (φ : ℝ → ℝ) :
    (∫ s in Ioc (0:ℝ) (T:ℝ), (Ioc (0:ℝ) r).indicator φ s) =
      ∫ s in Ioc (0:ℝ) r, φ s := by
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hr)]

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.time_indicator
