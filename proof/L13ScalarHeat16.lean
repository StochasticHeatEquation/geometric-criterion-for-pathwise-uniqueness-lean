import L13BochnerRows16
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

/-- Time integral of the physical heat evolution of a scalar density. -/
def duhamelScalar (δ : Domain) (ξ : Plane → ℝ) (p : Plane) :=
  ∫ s in Ioc (0:ℝ) p.1, ∫ z, analyticKernel δ (p.1 - s) p.2 z * ξ (s,z)

lemma heat_body_meas (δ : Domain) (hξ : Measurable ξ) :
    Measurable (fun q : Plane × ℝ =>
      ∫ z, analyticKernel δ (q.1.1 - q.2) q.1.2 z * ξ (q.2,z)) := by
  have hm : Measurable (fun q : (Plane × ℝ) × ℝ =>
      analyticKernel δ (q.1.1.1 - q.1.2) q.1.1.2 q.2 * ξ (q.1.2,q.2)) :=
    ((analyticKernel_joint δ).comp
      (((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk measurable_fst.fst.snd).prodMk
        measurable_snd)).mul (hξ.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

lemma duhamelScalar_meas (δ : Domain) (hξ : Measurable ξ) : Measurable (duhamelScalar δ ξ) := by
  let k := fun q : Plane × ℝ => if q.2 ∈ Ioc (0:ℝ) q.1.1 then
    ∫ z, analyticKernel δ (q.1.1 - q.2) q.1.2 z * ξ (q.2,z) else 0
  have hm : Measurable k := by
    apply Measurable.ite
    · exact (measurableSet_lt (show Measurable (fun _ : Plane × ℝ => (0:ℝ))
        from measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)
    · exact heat_body_meas δ hξ
    exact measurable_const
  have he : duhamelScalar δ ξ = fun p => ∫ s, k (p,s) := by
    funext p
    rw [duhamelScalar,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Ioc (0:ℝ) p.1
    · rw [indicator_of_mem hr]
      unfold k
      exact (ite_eq_left hr).symm
    rw [indicator_of_notMem hr]
    unfold k
    exact (ite_eq_right hr).symm
  rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable


lemma heat_row_ae (hδ : ValidDomain δ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hlt : s.toNNReal < r.toNNReal) {v : H}
    (hv : ⇑v =ᵐ[volume] fun z => ξ (s,z)) :
    ⇑(op hδ s.toNNReal r.toNNReal v) =ᵐ[volume]
      fun x => ∫ z, analyticKernel δ (r-s) x z * ξ (s,z) := by
  filter_upwards [Analytic.formula hδ hlt v] with x hx
  rw [hx,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ hs]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [hz]

lemma source_slice (hδ : ValidDomain δ) {a₀ : ℝ → H} (ha : AnyRank.Caps.Regular T a₀)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) (T:ℝ)) :
    IntegrableOn (fun s : ℝ => Spatial.heat (domProof δ hδ) s.toNNReal r.toNNReal (a₀ s))
      (Ioc (0:ℝ) r) volume :=
  Spatial.source_mem (s:=0) (t:=r) (g:=a₀) (domProof δ hδ) ha.1
    (ha.2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl))

set_option maxHeartbeats 120000 in
lemma j_meas (hδ : ValidDomain δ) (hξ : Measurable ξ) (r : ℝ) :
    Measurable (fun p : Plane => ∫ z, analyticKernel δ (r-p.1) p.2 z * ξ (p.1,z)) := by
  have hv : Measurable (fun p : Plane => ((r,p.2),p.1)) := by fun_prop
  have h := (heat_body_meas δ hξ).comp hv
  simp only [Function.comp_def] at h
  exact h

set_option maxHeartbeats 120000 in
lemma duhamel_point (hδ : ValidDomain δ) (hξ : Measurable ξ)
    {a₀ : ℝ → H} (ha : AnyRank.Caps.Regular T a₀)
    (he : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(a₀ r) =ᵐ[volume] fun z => ξ (r,z))
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) (T:ℝ)) :
      ⇑(Spatial.source (domProof δ hδ) 0 r a₀) =ᵐ[volume] fun x => duhamelScalar δ ξ (r,x) := by
  let u := fun s : ℝ => Spatial.heat (domProof δ hδ) s.toNNReal r.toNNReal (a₀ s)
  let j := fun p : Plane => ∫ z, analyticKernel δ (r-p.1) p.2 z * ξ (p.1,z)
  have hm : Measurable j := j_meas hδ hξ r
  have hl : volume.restrict (Ioc (0:ℝ) r) ≤ volume.restrict (Ioc (0:ℝ) (T:ℝ)) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl
  have hu : IntegrableOn u (Ioc (0:ℝ) r) :=
    source_slice hδ ha hr
  have ht : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) r), s.toNNReal < r.toNNReal := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply (Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr
    rw [Real.coe_toNNReal _ hr.1.le]
    exact hs.2

  have hk : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) r), ⇑(u s) =ᵐ[volume] fun x => j (s,x) := by
    filter_upwards [ae_mono hl he,ht,ae_restrict_mem measurableSet_Ioc] with s hs ht' hs'
    exact heat_row_ae (ξ:=ξ) (r:=r) (s:=s) (v:=a₀ s) hδ hr.1.le hs'.1.le ht' hs
  exact bochner_rows (m₀:=volume.restrict (Ioc (0:ℝ) r)) (u₀:=u) (ξ:=j) hu hm hk

theorem duhamel_rows (hδ : ValidDomain δ) (hξ : Measurable ξ)
    {a₀ : ℝ → H} (ha : AnyRank.Caps.Regular T a₀)
    (he : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(a₀ r) =ᵐ[volume] fun z => ξ (r,z)) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ⇑(Spatial.source (domProof δ hδ) 0 r a₀) =ᵐ[volume] fun x => duhamelScalar δ ξ (r,x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact duhamel_point hδ hξ ha he hr

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.duhamel_rows
