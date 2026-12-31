import L13Bridge15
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

variable {φ : Ω → ℝ → ℝ}

lemma transfer_scalar {x y : Ω → ℝ} (hx : Measurable[F t] x) (he : x =ᵐ[P] y) :
    Measurable[F t] y := by
  intro A hA
  have hm := hx hA
  have hn (B : Set Ω) (hb : ∀ ω ∈ B, x ω ≠ y ω) : MeasurableSet[F t] B := by
    apply Filtration.IsComplete.measurableSet_of_null (μ:=P)
    exact measure_mono_null (show B ⊆ {ω | ¬ x ω = y ω} from fun ω h => hb ω h)
      (ae_iff.mp he)
  have h₁ := hn ((x ⁻¹' A) \ (y ⁻¹' A)) fun ω h e => h.2 (show y ω ∈ A from e ▸ h.1)
  have h₂ := hn ((y ⁻¹' A) \ (x ⁻¹' A)) fun ω h e => h.2 (show x ω ∈ A from e.symm ▸ h.1)
  have eq : y ⁻¹' A = ((x ⁻¹' A) \ ((x ⁻¹' A) \ (y ⁻¹' A))) ∪ ((y ⁻¹' A) \ (x ⁻¹' A)) := by
    ext ω
    simp only [mem_union,Set.mem_sdiff]
    tauto
  rw [eq]
  exact (hm.diff h₁).union h₂

include P in
lemma integral_past_bound
    {σ : Measure ℝ} [IsFiniteMeasure σ] {C : ℝ}
    (hm : Measurable (Function.uncurry φ)) (hb : ∀ ω z, ‖φ ω z‖ ≤ C)
    (ha : ∀ z, Measurable[F t] (fun ω => φ ω z)) :
    Measurable[F t] (fun ω => ∫ z, φ ω z ∂σ) := by
  obtain ⟨u,hu,he⟩ := AnyRank.MP.past_average (ν:=σ) (μ:=P) (F.le t) hm hb (ae_of_all _ ha)
  exact transfer_scalar (P:=P) hu he


include P in
lemma past_positive (hm : Measurable (Function.uncurry φ))
    (ha : ∀ z, Measurable[F t] (fun ω => φ ω z)) :
    Measurable[F t] (fun ω => ∫⁻ z, ENNReal.ofReal (φ ω z)) := by
  let D := fun n : ℕ => Icc (-(n:ℝ)) (n:ℝ)
  let k := fun (n : ℕ) ω z => min (max (φ ω z) 0) (n:ℝ)
  let a := fun (n : ℕ) ω z => (D n).indicator (fun z => ENNReal.ofReal (k n ω z)) z
  have md (n) : MeasurableSet (D n) := measurableSet_Icc
  have mk (n) : Measurable (Function.uncurry (k n)) := (hm.max measurable_const).min measurable_const
  have bk (n) (ω : Ω) (z : ℝ) : ‖k n ω z‖ ≤ n := by
    rw [Real.norm_of_nonneg (show 0 ≤ k n ω z from le_min (le_max_right ..) (Nat.cast_nonneg _))]
    exact min_le_right ..
  have he (n) : Measurable[F t] (fun ω => ∫⁻ z, a n ω z) := by
    let σ := volume.restrict (D n)
    haveI : IsFiniteMeasure σ := by unfold σ D; infer_instance
    have hi := integral_past_bound (P:=P) (F:=F) (t:=t) (σ:=σ) (mk n) (bk n)
      (fun z => ((ha z).max measurable_const).min measurable_const)
    convert hi.ennreal_ofReal using 1
    funext ω
    unfold a
    rw [lintegral_indicator (md n)]
    symm
    have hk : Measurable (k n ω) := (mk n).comp (measurable_const.prodMk measurable_id)
    exact ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hk.aestronglyMeasurable (n:ℝ) (ae_of_all _ (bk n ω)))
      (ae_of_all _ fun z => le_min (le_max_right ..) (Nat.cast_nonneg _))
  convert Measurable.iSup he using 1
  funext ω
  have hm' (n) : Measurable (a n ω) :=
    (((mk n).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).indicator (md n)
  have hl : Monotone (fun n => a n ω) := by
    intro n m h z
    by_cases hz : z ∈ D n
    · have hz' : z ∈ D m := ⟨(neg_le_neg (Nat.cast_le.mpr h)).trans hz.1,
        hz.2.trans (Nat.cast_le.mpr h)⟩
      simp only [a,indicator_of_mem hz,indicator_of_mem hz']
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
    simp [a,hz]
  rw [← lintegral_iSup hm' hl]
  apply lintegral_congr
  intro z
  symm
  apply le_antisymm
  · refine iSup_le fun n => ?_
    by_cases hz : z ∈ D n
    · simp only [a,indicator_of_mem hz]
      refine (ENNReal.ofReal_le_ofReal (min_le_left ..)).trans ?_
      rw [max_def]
      split <;> simp
    simp [a,hz]
  obtain ⟨n,hn⟩ := exists_nat_gt (max |z| (max (φ ω z) 0))
  have hz : z ∈ D n := abs_le.mp ((le_max_left ..).trans hn.le)
  refine le_iSup_of_le n ?_
  simp only [a,indicator_of_mem hz,k,min_eq_left ((le_max_right ..).trans hn.le)]
  exact ENNReal.ofReal_le_ofReal (le_max_left ..)

include P in
theorem past_row (hm : Measurable (Function.uncurry φ))
    (ha : ∀ z, Measurable[F t] (fun ω => φ ω z)) :
    Measurable[F t] (fun ω => asRow (φ ω)) := by
  have hs : MeasurableSet[F t] {ω | MemLp (φ ω) 2 volume} := by
    have h := past_positive (P:=P) (F:=F) (t:=t) (φ:=fun ω z => φ ω z ^ 2)
      (hm.pow_const 2) (fun z => (ha z).pow_const 2)
    have e : {ω | MemLp (φ ω) 2 volume} =
        {ω | (∫⁻ z, ENNReal.ofReal (φ ω z ^ 2)) < ∞} := by
      ext ω
      have hv : Measurable (φ ω) := hm.comp (measurable_const.prodMk measurable_id)
      simp only [mem_setOf_eq,memLp_two_iff_integrable_sq hv.aestronglyMeasurable]
      have he : (∫⁻ z, ENNReal.ofReal (φ ω z ^ 2)) = ∫⁻ z, ‖φ ω z ^ 2‖ₑ := by
        apply lintegral_congr
        intro z
        exact (Real.enorm_of_nonneg (sq_nonneg _)).symm
      rw [he]
      exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2, fun h =>
        ⟨(hv.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
    rw [e]
    exact measurableSet_lt h measurable_const
  apply @Spatial.weak Ω (F t) (fun ω => asRow (φ ω))
  intro u
  let f := fun (ω : Ω) (z : ℝ) => u z * φ ω z
  have mf : Measurable (Function.uncurry f) :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).mul hm
  have af (z) : Measurable[F t] (fun ω => f ω z) := measurable_const.mul (ha z)
  let q := fun ω => (∫⁻ z, ENNReal.ofReal (f ω z)).toReal -
       (∫⁻ z, ENNReal.ofReal (-f ω z)).toReal
  have mq : Measurable[F t] q :=
    (past_positive (P:=P) mf af).ennreal_toReal.sub
      (past_positive (P:=P) (F:=F) (t:=t) (φ:=fun ω z => -f ω z) mf.neg
        (fun z => (af z).neg)).ennreal_toReal
  convert mq.indicator hs using 1
  funext ω
  by_cases h : MemLp (φ ω) 2 volume
  · rw [indicator_of_mem (show ω ∈ {ω | MemLp (φ ω) 2 volume} from h), asRow, dite_eq_left h]
    have hi : Integrable (f ω) volume := (Lp.memLp u).integrable_mul h
    unfold q
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with z hz
    rw [Real.inner_apply,hz]
  rw [indicator_of_notMem (show ω ∉ {ω | MemLp (φ ω) 2 volume} from h),asRow,dite_eq_right h,
    inner_zero_right]

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.past_row
