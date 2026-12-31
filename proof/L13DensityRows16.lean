import L13PastScalar16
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

/-- A jointly measurable scalar source, extended by zero from the domain.
    Adaptedness is required for each spatial point. Integrability is pathwise. -/
structure ScalarData (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0)
    (δ : Domain) (ρ : Ω → Plane → ℝ) : Prop where
  joint : Measurable (Function.uncurry ρ)
  past : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), ∀ z, Measurable[F r.toNNReal] (fun ω => ρ ω (r,z))
  off : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.2 ∉ spatialDomain δ → ρ ω p = 0
  mass : ∀ᵐ ω ∂P, Integrable (ρ ω) (Clock.spaceTime T)
  square : ∀ᵐ ω ∂P, MemLp (ρ ω) 2 (Clock.spaceTime T)

def densityRow (ρ : Ω → Plane → ℝ) (ω : Ω) (r : ℝ) : H := asRow fun z => ρ ω (r,z)

lemma density_joint (h : ScalarData P F T δ ρ) :
    Measurable (Function.uncurry (densityRow ρ)) := by
  apply asRow_meas (v:=fun p : Ω × ℝ => fun z => ρ p.1 (p.2,z))
  exact h.joint.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

lemma density_adapted (h : ScalarData P F T δ ρ) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) (T:ℝ)) :
    Measurable[F r.toNNReal] (fun ω => densityRow ρ ω r) := by
  apply past_row (P:=P) (φ:=fun ω z => ρ ω (r,z))
  · exact h.joint.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact h.past r hr

lemma density_rep (h : ScalarData P F T δ ρ) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ⇑(densityRow ρ ω r) =ᵐ[volume] fun z => ρ ω (r,z) := by
  filter_upwards [h.square] with ω hw
  have hp : Measurable (ρ ω) := h.joint.comp (measurable_const.prodMk measurable_id)
  have ha := hp.eNorm.pow_const (2:ℕ)
  have hf := ENNReal.pow_ne_top (n:=2) hw.eLpNorm_lt_top.ne
  rw [lp_sq hw.aestronglyMeasurable,Clock.spaceTime,lintegral_prod _ ha.aemeasurable] at hf
  filter_upwards [ae_lt_top ha.lintegral_prod_right' hf] with s hs
  have hr : Measurable (fun z => ρ ω (s,z)) := hp.comp (measurable_const.prodMk measurable_id)
  have hl : MemLp (fun z => ρ ω (s,z)) 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hr.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using hs
  rw [densityRow,asRow,dite_eq_left hl]
  exact hl.coeFn_toLp

set_option maxHeartbeats 170000 in
lemma general_square {a : ℝ → H} (hm : Measurable a) (hp : Measurable ξ)
    (hω : MemLp ξ 2 (Clock.spaceTime T))
    (hr : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(a r) =ᵐ[volume] fun z => ξ (r,z)) :
    MemLp a 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) := by
  have he : eLpNorm a 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) ^ 2 =
      eLpNorm ξ 2 (Clock.spaceTime T) ^ 2 := by
    rw [lp_sq hm.aestronglyMeasurable,lp_sq hp.aestronglyMeasurable,Clock.spaceTime,
      lintegral_prod _ (hp.eNorm.pow_const (2:ℕ)).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hr] with s hs
    rw [Lp.eNorm_def,lp_sq (Lp.aestronglyMeasurable _)]
    exact lintegral_congr_ae (hs.mono fun x hx => by dsimp only; rw [hx])
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [← lp_sq hm.aestronglyMeasurable,he]
  exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hω.eLpNorm_lt_top.ne)
set_option maxHeartbeats 120000 in
lemma row_section (h : ScalarData P F T δ ρ) (ω : Ω) :
    Measurable (densityRow ρ ω) := by
  have hj : Measurable (fun r : ℝ => (ω,r)) := measurable_const.prodMk measurable_id
  have hm := (density_joint h).comp hj
  simp only [Function.comp_def,Function.uncurry] at hm
  exact hm

set_option maxHeartbeats 110000 in
lemma density_square (h : ScalarData P F T δ ρ) :
    Density P T (densityRow ρ) := by
  unfold AnyRank.Caps.Density
  filter_upwards [h.square,density_rep h] with ω hω hr
  have hp : Measurable (ρ ω) := h.joint.comp (measurable_const.prodMk measurable_id)
  exact ⟨row_section h ω,general_square (T:=T) (a:=densityRow ρ ω) (ξ:=ρ ω)
    (row_section h ω) hp hω hr⟩

lemma density_support (h : ScalarData P F T δ ρ) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      mask δ (densityRow ρ ω r) = densityRow ρ ω r := by
  filter_upwards [h.off,density_rep h] with ω hω hr
  filter_upwards [Measure.ae_ae_of_ae_prod hω,hr] with r h₁ h₂
  apply Lp.ext
  filter_upwards [mask_ae δ (densityRow ρ ω r),h₁,h₂] with z hz hh he
  rw [hz]
  by_cases h : z ∈ spatialDomain δ
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h,he,hh h]

lemma density_order (h : ScalarData P F T δ ρ) (h' : ScalarData P F T δ' ρ')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p ∧ ρ ω p ≤ ρ' ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ densityRow ρ ω r ∧ densityRow ρ ω r ≤ densityRow ρ' ω r := by
  filter_upwards [ho,density_rep h,density_rep h'] with ω hw hr hr'
  filter_upwards [Measure.ae_ae_of_ae_prod hw,hr,hr'] with r h₁ h₂ h₃
  refine ⟨(Lp.coeFn_nonneg _).mp ?_,(Lp.coeFn_le _ _).mp ?_⟩
  · filter_upwards [h₁,h₂] with z hz he
    exact he.symm ▸ hz.1
  filter_upwards [h₁,h₂,h₃] with z hz he he'
  rw [he,he']
  exact hz.2

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.density_adapted
#print axioms OrderChain.StabilityB.Bridge.density_order
