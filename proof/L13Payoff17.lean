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

def payoff (hδ : ValidDomain δ) (t : ℝ≥0) (f : ℝ → ℝ) (q : Loc) :=
  propTest (spatialDomain δ) (analyticRows δ hδ) f t q.1 q.2

lemma payoff_meas (hδ : ValidDomain δ) (t : ℝ≥0) (hf : Measurable f) :
    Measurable (payoff hδ t f) := test_meas _ hf t _

lemma payoff_zero (hδ : ValidDomain δ) (t : ℝ≥0) (f : ℝ → ℝ)
    (q : Loc) (h : ¬ q.1 ≤ t) : payoff hδ t f q = 0 := by
  simp only [payoff,propTest,ite_eq_right (show q.1 ≠ t from fun e => h e.le),
    ite_eq_right (not_lt.mpr (lt_of_not_ge h).le)]

lemma payoff_time (hδ : ValidDomain δ) (ht : t ≤ T) (f : ℝ → ℝ) (ξ : Plane → ℝ) :
    (∫ p, ξ p * payoff hδ t f (place p) ∂Clock.spaceTime T) = stripPair hδ ξ t f := by
  let k := fun p => ξ p * payoff hδ t f (place p)
  let S := (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ) : Set Plane)
  have hs : MeasurableSet S := measurable_fst measurableSet_Ioc
  have hd : S ⊆ (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) : Set Plane) :=
    preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))
  change (∫ p, k p ∂Clock.spaceTime T) = ∫ p, k p ∂Clock.spaceTime t
  trans ∫ p, S.indicator k p ∂Clock.spaceTime T
  · apply integral_congr_ae
    filter_upwards [time_open T] with p hp
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    have hn : ¬ (place p).1 ≤ t := fun he => h ⟨hp.1,Real.toNNReal_le_iff_le_coe.mp he⟩
    simp only [k,payoff_zero hδ t f (place p) hn,mul_zero]
  rw [integral_indicator hs,spaceTime_eq,spaceTime_eq,Measure.restrict_restrict_of_subset hd]

lemma payoff_src (hδ : ValidDomain δ) {ω : Ω} (hi : proper T δ I ω)
    (hm : Measurable ξ) (hp : ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ξ p)
    (hd : ∀ᵐ p ∂Clock.spaceTime T, p.2 ∉ spatialDomain δ → ξ p = 0)
    (hκ : κ.toMeasure = combined T ξ I ω) (ht : t ≤ T)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ q in Iic t ×ˢ spatialDomain δ, stableTest δ t f q ∂κ.toMeasure) =
      stripPair hδ ξ t f + echo δ I ω t f := by
  have hs : ∀ᵐ q ∂κ.toMeasure, q ∈ (univ : Set ℝ≥0) ×ˢ spatialDomain δ :=
    hκ.symm ▸ same_domain hm hd hi
  have hk := payoff_meas hδ t hf
  have ki : Integrable (payoff hδ t f) κ.toMeasure :=
    Integrable.of_bound hk.aestronglyMeasurable M (ae_of_all _ fun q =>
      test_bound (domProof δ hδ) (spatialDomain_meas δ) hb t q.1 q.2)
  trans ∫ q, payoff hδ t f q ∂κ.toMeasure
  · rw [← integral_indicator (measurableSet_Iic.prod (spatialDomain_meas δ))]
    apply integral_congr_ae
    filter_upwards [hs] with q hq
    by_cases h : q.1 ≤ t
    · rw [indicator_of_mem (show q ∈ Iic t ×ˢ spatialDomain δ from ⟨h,hq.2⟩)]
      exact (analytic_propTest δ hδ f t q.1 hq.2).symm
    rw [indicator_of_notMem (show q ∉ Iic t ×ˢ spatialDomain δ from fun h' => h h'.1),
      payoff_zero hδ t f q h]
  rw [hκ] at ki ⊢
  rw [(combined_read hm hp hk ki).2,payoff_time hδ ht,echo]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (I.time i ω).untopA ≤ t ↔ I.time i ω ≤ (t:Impulse.Time) := by
    rw [← WithTop.coe_le_coe,finite_time (hi i).1]
  by_cases hh : I.time i ω ≤ (t:Impulse.Time)
  · rw [ite_eq_left hh]
    apply integral_congr_ae
    filter_upwards [(hi i).2] with z hz
    exact analytic_propTest δ hδ f t _ hz
  rw [ite_eq_right hh]
  exact integral_eq_zero_of_ae (ae_of_all _ fun z => payoff_zero hδ t f _ (mt he.mp hh))

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.payoff_src
