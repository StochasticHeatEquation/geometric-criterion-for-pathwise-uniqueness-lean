import L13ReadExists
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

lemma layer_finite (hv : Group16Stop.FieldL2 P F T v) (n : ℕ) :
    (∫⁻ ω, ∫⁻ p, ‖slice (diffAt (layer T v n) v 0) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞ := by
  let σ := fun _ : Ω => T
  let u := diffAt (layer T v n) v 0
  have hp : PredictableField F u := (hv.stopped (zero_field P F T) (layer_stop hv n)).pred
  have h (ω : Ω) : (∫⁻ p, ‖slice u ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤ (n : ℝ≥0∞) := by
    have hx := stopped_pathEnergy_le (v-0) n ω
    have hm : Measurable (slice u ω) := slice_meas (show Tail.Pred F _ from hp) ω
    rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
    refine le_trans ?_ ((lintegral_mono' (Measure.restrict_le_self
      (s:=Ioc (0:ℝ) (T:ℝ))) le_rfl).trans hx)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply lintegral_mono
    intro z
    by_cases he : (s.toNNReal : WithTop ℝ≥0) ≤ liftTime (layer T v n) ω
    · have hsn := (he.trans (le_of_eq (cut_eq σ (v-0) n ω))).trans (min_le_right ..)
      simp only [u,slice,diffAt,ite_eq_left he,zeroExtendField,ite_eq_left hs.1.le,
        stopField,ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) hsn),eNorm_pow,le_refl]
    · simp only [u,slice,diffAt,ite_eq_right he,eNorm_zero,zero_pow (by decide : 2 ≠ 0),zero_le]
  exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : Ω, (n:ℝ≥0∞) ∂P) ≠ ∞) (lintegral_mono h)

lemma scalar_layer (B : Integral P F T) (hd : KernelDom K) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) (hb : Multiplier F D b L)
    (hv : Group16Stop.FieldL2 P F T v) (hs : IsStoppingTime F (liftTime σ)) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, σ ω = T → B.scalar (testField D K f t b (diffAt σ v 0)) t ω =
      B.scalar (testField D K f t b v) t ω := by
  have he : part σ t D K f b (diffAt σ v 0) = part σ t D K f b v := by
    funext s ω z
    simp only [part,stopField,testField,diffAt,liftTime,cutAtTest,WithTop.coe_le_coe,
      le_min_iff,Pi.zero_apply,sub_zero]
    split_ifs <;> first | rfl | grind
  have hu := hv.stopped (zero_field P F T) hs
  have h := part_at B hd hD hf hm hb hu hs ht
  rw [he] at h
  filter_upwards [h,part_at B hd hD hf hm hb hv hs ht] with ω h₁ h₂ hω
  exact (h₁ hω).symm.trans (h₂ hω)

lemma past_layer (B : Integral P F T) (ha : ScalarAdapted B) (A : Heat)
    (hb : Multiplier F D b L) (hv : Group16Stop.FieldL2 P F T v)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      σ ω = T → canon (Past.field B A b v) r.toNNReal ω =
        canon (Past.field B A b (diffAt σ v 0)) r.toNNReal ω := by
  let u := diffAt σ v 0
  have hu : Group16Stop.FieldL2 P F T u := hv.stopped (zero_field P F T) hs
  have hm : MeasurableSet {p : Ω × ℝ | σ p.1 = T} := by
    have he : {p : Ω × ℝ | σ p.1 = T} =
        {p : Ω × ℝ | liftTime σ p.1 = (T : WithTop ℝ≥0)} := by
      ext p
      simp only [Set.mem_setOf_eq,liftTime]
      exact ⟨fun h => congrArg (fun t : ℝ≥0 => (t:WithTop ℝ≥0)) h, fun h => WithTop.coe_injective h⟩
    rw [he]
    exact measurableSet_eq_fun ((hs.measurable.mono hs.measurableSpace_le le_rfl).comp measurable_fst) measurable_const
  have h₁ := canon_meas (Past.field_pred B A b v hb hv ha)
  have h₂ := canon_meas (Past.field_pred B A b u hb hu ha)
  have hB : MeasurableSet {p : Ω × ℝ | σ p.1 = T →
      canon (Past.field B A b v) p.2.toNNReal p.1 =
      canon (Past.field B A b u) p.2.toNNReal p.1} := by
    simp only [imp_iff_not_or]
    exact hm.compl.union (measurableSet_eq_fun h₁ h₂)
  apply (Measure.ae_ae_comm (p:=fun ω (r : ℝ) => σ ω = T →
      canon (Past.field B A b v) r.toNNReal ω = canon (Past.field B A b u) r.toNNReal ω) hB).mp
  filter_upwards [past_single B A hb hv hs ht,Past.field_eq B A b v hb hv,
    Past.field_eq B A b u hb hu] with ω hw hw₁ hw₂
  filter_upwards [Measure.ae_ae_of_ae_prod hw,Measure.ae_ae_of_ae_prod hw₁,
    Measure.ae_ae_of_ae_prod hw₂,ae_restrict_mem measurableSet_Ioc] with r hr hr₁ hr₂ ht' hω
  have he : r.toNNReal ≤ σ ω := by
    rw [hω]
    exact (Real.toNNReal_le_iff_le_coe).mpr ht'.2
  have hl : Past.field B A b v r.toNNReal ω =ᵐ[volume] Past.field B A b u r.toNNReal ω := by
    filter_upwards [hr,hr₁,hr₂] with z hz hz₁ hz₂
    exact hz₁.trans ((hz he).trans hz₂.symm)
  unfold canon
  by_cases h : MemLp (Past.field B A b v r.toNNReal ω) 2 volume
  · exact (asRow_eq h.coeFn_toLp).trans (asRow_eq (h.coeFn_toLp.trans hl)).symm
  have h' : ¬ MemLp (Past.field B A b u r.toNNReal ω) 2 volume := fun hh => h (hh.ae_eq hl.symm)
  rw [asRow,asRow,dite_eq_right h,dite_eq_right h']

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.layer_finite
#print axioms OrderChain.StabilityB.Bridge.scalar_layer
#print axioms OrderChain.StabilityB.Bridge.past_layer
