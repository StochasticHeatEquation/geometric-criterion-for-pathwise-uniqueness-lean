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

def place (p : Plane) : Loc := (p.1.toNNReal,p.2)
lemma place_meas : Measurable place :=
  (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd

def byDensity (T : ℝ≥0) (ξ : Plane → ℝ) : Measure Loc :=
  ((Clock.spaceTime T).withDensity (fun p => ENNReal.ofReal (ξ p))).map place

def pointMass (s : ℝ≥0) (ζ : FiniteMeasure ℝ) : Measure Loc :=
  ζ.toMeasure.map (fun z => (s,z))

def combined (T : ℝ≥0) (ξ : Plane → ℝ) (I : Inserts F n) (ω : Ω) : Measure Loc :=
  byDensity T ξ + ∑ i, pointMass (I.time i ω).untopA (I.mass i ω)

def proper (T : ℝ≥0) (δ : Domain) (I : Inserts F n) (ω : Ω) : Prop :=
  ∀ i, I.time i ω ≤ (T:WithTop ℝ≥0) ∧
    ∀ᵐ z ∂(I.mass i ω).toMeasure, z ∈ spatialDomain δ

lemma proper_supported (hI : ∀ᵐ ω ∂P, proper T δ I ω) :
    ∀ t, t ≤ T → SupportedAt P δ I t :=
  inserted_support (hI.mono fun ω h i _ => (h i).2)

lemma same_domain {ω : Ω} (hm : Measurable ξ)
    (hd : ∀ᵐ p ∂Clock.spaceTime T, p.2 ∉ spatialDomain δ → ξ p = 0) (hi : proper T δ I ω) :
    ∀ᵐ q ∂combined T ξ I ω, q ∈ (univ : Set ℝ≥0) ×ˢ spatialDomain δ := by
  have ms : MeasurableSet ((univ : Set ℝ≥0) ×ˢ spatialDomain δ) :=
    MeasurableSet.univ.prod (spatialDomain_meas δ)
  rw [combined,ae_add_measure_iff,← Measure.sum_fintype,Measure.ae_sum_iff]
  constructor
  · unfold byDensity
    apply (ae_map_iff (p:=fun q : Loc => q ∈ (univ : Set ℝ≥0) ×ˢ spatialDomain δ)
      place_meas.aemeasurable ms).mpr
    apply (ae_withDensity_iff hm.ennreal_ofReal).mpr
    filter_upwards [hd] with p h hp
    refine ⟨mem_univ _,?_⟩
    by_contra hh
    exact hp (by rw [h hh,ENNReal.ofReal_zero])
  intro i
  unfold pointMass
  apply (ae_map_iff (p:=fun q : Loc => q ∈ (univ : Set ℝ≥0) ×ˢ spatialDomain δ)
    (f:=fun z : ℝ => ((I.time i ω).untopA,z))
    (measurable_const.prodMk measurable_id).aemeasurable ms).mpr
  exact (hi i).2.mono fun z hz => ⟨mem_univ _,hz⟩

lemma combined_read {ω : Ω} {k : Loc → ℝ}
    (hm : Measurable ξ) (hp : ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ξ p) (hk : Measurable k)
    (ki : Integrable k (combined T ξ I ω)) :
    Integrable (fun p => ξ p * k (place p)) (Clock.spaceTime T) ∧
      (∫ q, k q ∂combined T ξ I ω) =
      (∫ p, ξ p * k (place p) ∂Clock.spaceTime T) +
        ∑ i, ∫ z, k ((I.time i ω).untopA,z) ∂(I.mass i ω).toMeasure := by
  have h := integrable_add_measure.mp ki
  have hh := (integrable_map_measure hk.aestronglyMeasurable place_meas.aemeasurable).mp h.1
  have ht : ∀ᵐ p ∂Clock.spaceTime T, ENNReal.ofReal (ξ p) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun p => (ENNReal.ofReal (ξ p)).toReal • (k ∘ place) p)
      =ᵐ[Clock.spaceTime T] fun p => ξ p * k (place p) := by
    filter_upwards [hp] with p h
    rw [smul_eq_mul,ENNReal.toReal_ofReal h]
    rfl
  refine ⟨((integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal ht).mp hh).congr he,?_⟩
  rw [combined,integral_add_measure h.1 h.2,byDensity,
    integral_map place_meas.aemeasurable hk.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal ht,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp h.2)]
  congr 1
  · exact integral_congr_ae he
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (measurable_const.prodMk measurable_id).aemeasurable hk.aestronglyMeasurable

lemma finite_time {r : Impulse.Time} (h : r ≤ (T:Impulse.Time)) :
    (r.untopA:Impulse.Time) = r := by
  cases r with
  | none => exact False.elim ((not_le_of_gt (WithTop.coe_lt_top T)) h)
  | some r => rfl

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.combined_read
