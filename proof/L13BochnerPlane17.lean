import L13ScalarPositive16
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

variable {S : Set Plane} {ι : Type*} [MeasurableSpace ι] {m₀ : Measure ι}
    {u₀ : ι → Space} {Φ : ι × Plane → ℝ}

lemma plane_local (v : Space) (hs : volume S < ∞) : IntegrableOn (⇑v) S volume := by
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
  exact ((Lp.memLp v).restrict S).integrable (by norm_num)

lemma plane_indicator (hS : MeasurableSet S) (hs : volume S < ∞) (v : Space) :
    ⟪indicatorConstLp 2 hS hs.ne (1:ℝ),v⟫ = ∫ z in S, v z := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [Real.inner_apply,one_mul,mul_one]

lemma plane_bound (hS : MeasurableSet S) (hs : volume S < ∞) (v : Space) :
    ‖∫ z in S, ‖v z‖‖ ≤ ‖indicatorConstLp 2 hS hs.ne (1:ℝ)‖ * ‖v‖ := by
  have he : (∫ z in S, ‖v z‖) = ∫ z in S, |v| z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=S) (Lp.coeFn_abs v)] with z hz
    rw [hz,Real.norm_eq_abs]
  rw [he,← plane_indicator hS hs]
  simpa only [norm_abs_eq_norm] using norm_inner_le_norm (𝕜:=ℝ)
    (indicatorConstLp 2 hS hs.ne (1:ℝ)) |v|

lemma plane_integrable [SFinite m₀] (hu : Integrable u₀ m₀) (hm : Measurable Φ)
    (he : ∀ᵐ r ∂m₀, ⇑(u₀ r) =ᵐ[volume] fun z => Φ (r,z))
    (hS : MeasurableSet S) (hs : volume S < ∞) :
    Integrable Φ (m₀.prod (volume.restrict S)) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [he] with r hr
    exact (plane_local (u₀ r) hs).congr (ae_restrict_of_ae hr)
  have hk := hu.norm.const_mul ‖indicatorConstLp 2 hS hs.ne (1:ℝ)‖
  apply hk.mono' (hm.norm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict S)).aestronglyMeasurable
  filter_upwards [he] with r hr
  have h : (∫ z in S, ‖Φ (r,z)‖) = ∫ z in S, ‖u₀ r z‖ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=S) hr] with z hz
    rw [hz]
  rw [h]
  exact plane_bound hS hs (u₀ r)

theorem plane_bochner [SFinite m₀] (hu : Integrable u₀ m₀) (hm : Measurable Φ)
    (he : ∀ᵐ r ∂m₀, ⇑(u₀ r) =ᵐ[volume] fun z => Φ (r,z)) :
    ⇑(∫ r, u₀ r ∂m₀) =ᵐ[volume] fun z => ∫ r, Φ (r,z) ∂m₀ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ h => plane_local _ h) (fun S hS hs => ?_) ?_
  · exact (plane_integrable hu hm he hS hs).integral_prod_right
  intro S hS hs
  have hi := plane_integrable hu hm he hS hs
  rw [← plane_indicator hS hs,← integral_inner hu,← integral_integral_swap
    (f:=fun r z => Φ (r,z)) hi]
  apply integral_congr_ae
  filter_upwards [he] with r hr
  rw [plane_indicator hS hs]
  exact integral_congr_ae (ae_restrict_of_ae hr)


lemma plane_sections [SFinite m₀] (hu : Integrable u₀ m₀) (hm : Measurable Φ)
    (he : ∀ᵐ r ∂m₀, ⇑(u₀ r) =ᵐ[volume] fun z => Φ (r,z)) :
    ∀ᵐ p ∂(volume : Measure Plane), Integrable (fun r => Φ (r,p)) m₀ := by
  let μ : Measure Plane := volume
  have h (n : ℕ) : ∀ᵐ p ∂μ, p ∈ spanningSets μ n → Integrable (fun r => Φ (r,p)) m₀ := by
    rw [← ae_restrict_iff' (measurableSet_spanningSets μ n)]
    have hh := plane_integrable hu hm he (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n)
    exact hh.prod_left_ae
  filter_upwards [ae_all_iff.mpr h] with p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets μ n from by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact hp n hn

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.plane_sections
#print axioms OrderChain.StabilityB.Bridge.plane_bochner
