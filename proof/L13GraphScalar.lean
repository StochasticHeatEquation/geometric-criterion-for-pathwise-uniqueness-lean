import L13Split14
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

lemma window_part (a : Frame) (ht : t ≤ T) (σ : Ω → ℝ≥0) (b u : ScalarField Ω)
    (D : Set ℝ) (K : Rows A) (f : ℝ → ℝ) :
    timeWindow 0 t (project a (testField D K f t (stopField (liftTime σ) b) u)) =
      timeWindow 0 T (project a (part σ t D K f b u)) := by
  have hs : testField D K f t (stopField (liftTime σ) b) u =
      stopField (liftTime σ) (testField D K f t b u) := by
    funext q ω y
    simp only [testField,stopField]
    split <;> simp
  rw [hs,part,SpatialInput.stop,SpatialInput.stop]
  funext q ω y
  simp only [timeWindow,stopField,liftTime,cutAtTest,WithTop.coe_le_coe,le_min_iff,mem_Ioc]
  split_ifs <;> first | rfl | grind

lemma nested_eq {z : (elementarySubspace P F).topologicalClosure}
    {G : ℝ × Ω × ℝ → ℝ} (hG : Measurable G)
    (h : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume, z.val (r,ω,y) = G (r,ω,y)) :
    (z.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)] G := by
  have hz := Lp.stronglyMeasurable z.val
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hz.measurable hG)).mpr
  filter_upwards [h] with r hr
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hz.measurable.comp (measurable_const.prodMk measurable_id))
    (hG.comp (measurable_const.prodMk measurable_id)))).mpr hr

lemma scaled_read {z : (elementarySubspace P F).topologicalClosure}
    {G : ScalarField Ω} (hg : Group16Stop.FieldL2 P F T G)
    (h : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume, z.val (r,ω,y) =
      Real.sqrt 2 * zeroExtendField (timeWindow 0 T G) (r,ω,y)) (W : WhiteNoise P F) :
    WalshLine.scalar W T G T =ᵐ[P] ⇑(closureIntegral W z) := by
  have he := nested_eq (z:=z) (G:=fun p => Real.sqrt 2 * zeroExtendField (timeWindow 0 T G) p)
    (measurable_const.mul (hg.pred.timeWindow 0 T).measurable_zeroExtend) h
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  let u := (Real.sqrt 2)⁻¹ • z
  have hx : (u.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
      zeroExtendField (timeWindow 0 T G) := by
    change ⇑((Real.sqrt 2)⁻¹ • z.val) =ᵐ[_] _
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [he] with p hq
    rw [Pi.smul_apply,smul_eq_mul,hq,inv_mul_cancel_left₀ hp]
  refine (OrderChain.Coordinate.read_closure W hg u hx).trans ?_
  unfold u
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)⁻¹ (closureIntegral W z)] with ω he'
  rw [he',Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hp]

theorem graph_scalar (hG : GraphRead a W) (hC : CoordinatePair a P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hc : Multiplier F U₀ c L₀) (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z)
    (hv : Group16Stop.FieldL2 P F T v) (hx : represents P T X (onD (spatialDomain δ) v))
    (hs : IsStoppingTime F (liftTime σ)) (ht : t ≤ T)
    (hi : RepresentsInput (R:=spatialProfile a) hδ (stopField (liftTime σ) c) X 0 t k)
    (hz : Ito (spatialProfile a) (onWhite a W) 0 t k Z)
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) (h₂ : MemLp f 2 volume) :
    ∀ᵐ ω ∂P, t ≤ σ ω →
      ⟪h₂.toLp _,Z ω⟫ = (SpatialInput.integral a W T).scalar
        (testField (spatialDomain δ) (analyticRows δ hδ) f t b v) t ω := by
  let D := spatialDomain δ
  let K := analyticRows δ hδ
  have he : ∀ s ω z, z ∈ D → stopField (liftTime σ) b s ω z =
      stopField (liftTime σ) c s ω z := by
    intro s ω z h
    simp only [stopField,hsame _ _ _ h]
  have hk := hC T δ hδ U₀ L L₀ _ _ v X (AnyRank.Caps.multiplier hb hs)
    (AnyRank.Caps.multiplier hc hs) he hv hx t ht f M hf hm h₂
  obtain ⟨z,hz₁,hz₂⟩ := hG t k Z hz (h₂.toLp _)
  let G := part σ t D K f b v
  have hg := part_mem (domProof δ hδ) (spatialDomain_meas _) hf hm hb hv hs t
  have hl : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume, z.val (r,ω,y) =
      Real.sqrt 2 * zeroExtendField (timeWindow 0 T (project a G)) (r,ω,y) := by
    unfold G
    rw [← window_part a ht]
    filter_upwards [hz₁,hk,ae_all_iff.mpr hi] with r h₁ h₂' h₃
    filter_upwards [h₁,h₂',ae_all_iff.mpr h₃] with ω hw hv' hr
    filter_upwards [hw,hv'] with y hy hy'
    rw [hy,← hy']
    exact Finset.sum_congr rfl fun i _ => by rw [hr i]
  have hp := scaled_read (z:=z) (SpatialInput.field a hg) hl W
  let B := SpatialInput.integral a W T
  have hstop := B.stop _ (test_input (domProof δ hδ) (spatialDomain_meas _) hf hm t hb hv)
    (cutAtTest σ t) (until_stop hs t) (fun ω => (min_le_right _ _).trans ht)
  filter_upwards [hp,hz₂,hstop] with ω h₁ h₂' h₃ hω
  rw [show cutAtTest σ t ω = t from min_eq_right hω] at h₃
  exact h₂'.symm.trans (h₁.symm.trans h₃)

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.graph_scalar
