import L13MixedOrder
import L13Prepend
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

lemma block_before (B C : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hv : Group16Stop.FieldL2 P F T v) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ᵐ ω ∂P, σ ω ≤ T) :
    energy P T η (diffAt σ (block B C A b v) 0) ≤
      energy P T η (block B C A b (diffAt σ v 0)) := by
  have hm := hv.stopped (zero_field P F T) hs
  apply lintegral_mono_ae
  filter_upwards [block_eq B C A hb hv,block_eq B C A hb hm,
    past_single B A hb hv hs ht,past_single C A hb hv hs ht] with ω h₁ h₂ h₃ h₄
  apply lintegral_mono_ae
  filter_upwards [h₁,h₂,h₃,h₄] with p he he' hx hy
  by_cases hp : p.1.toNNReal ≤ σ ω
  · rw [Picard.onlayer _ _ ω p hp,he,he',hx hp,hy hp]
  simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_right hp,mul_zero,
    eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]

theorem two_driver_bound (B C : Integral P F T) (ha : ScalarAdapted B) (hc : ScalarAdapted C)
    (hD : MeasurableSet D) (hb : Multiplier F D b L) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ᵐ ω ∂P, σ ω ≤ T) (hu : Driven B D A b u d) (hv : Driven C D A b v d)
    (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2) :
    energy P T η (onD D (diffAt σ u v)) ≤ 4 * energy P T η (block B C A b (diffAt σ v 0)) := by
  let z := block B C A b v
  have hz : Group16Stop.FieldL2 P F T z := (Past.field_maps B A b v hb hv.1 ha).sub
    (Past.field_maps C A b v hb hv.1 hc)
  have h : Driven B D A b v (d - slice z) := by
    refine ⟨hv.1,?_⟩
    filter_upwards [hv.2,block_eq B C A hb hv.1] with ω hw he
    filter_upwards [hw,he.filter_mono (ae_mono (strip_le T D))] with p hp hq
    simp only [hp,Pi.sub_apply,z,hq]
    ring
  have hc' : Change P T D d (d-slice z) z :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => sub_sub_cancel _ _
  exact (single_estimate B ha hD hb hs ht hu h hc' hz hη hr).trans
    (mul_le_mul_of_nonneg_left (block_before B C A hb hv.1 hs ht) zero_le)

theorem local_white_limit (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hη : 0 < η) (hr : noiseRate 2 L η ≤ 1/2) (n : ℕ) :
    let τ := cut σ (v-0) n
    Tendsto (fun k => energy P T η (onD D (diffAt τ (U k) v))) atTop (𝓝 0) := by
  intro τ
  let C := WalshLine.integral W T
  have hc : ScalarAdapted C := (WalshLine.spec W T).adapt
  have hτ := cut_stop hs (hv.1.sub (zero_field P F T)).pred n
  have hv' := hv.1.stopped (zero_field P F T) hτ
  have hf := cut_bound (P:=P) (T:=T) σ n hv'.pred hη
  have hn := same_W_vector_limit h hq (weighted_mem hη (hv'.drive_input A hb))
    (weighted_finite A hb hη hf)
  have hn' := ENNReal.Tendsto.const_mul (a:=4) hn (Or.inr (by norm_num))
  rw [mul_zero] at hn'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn'
    (fun _ => zero_le) ?_
  intro k
  have hr' : noiseRate (Bₙ k).a L η ≤ 1/2 := by rw [(h k).variance]; exact hr
  have he := two_driver_bound (Bₙ k) C (h k).adapt hc hD hb hτ
    (ht.mono fun ω hw => (cut_le σ (v-0) n ω).trans hw) (hu k) hv hη hr'
  rw [block_energy (Bₙ k) C A hb hv' hη] at he
  exact he

theorem white_layer (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hη : 0 < η) (hr : noiseRate 2 L η ≤ 1/2) (n : ℕ) :
    TendstoInMeasure (P.prod (Clock.spaceTime T))
      (fun k => scaled η (onD D (diffAt (layer T v n) (U k) v))) atTop 0 := by
  have ht : IsStoppingTime F (liftTime (fun _ => T)) :=
    isStoppingTime_const F T
  apply scaled_limit (F:=F)
  · intro k
    exact domain_pred hD ((hu k).1.stopped hv.1
      (cut_stop ht (hv.1.sub (zero_field P F T)).pred n)).pred
  exact local_white_limit h hq hD hb hu hv ht
    (ae_of_all _ fun _ => le_rfl) hη hr n

theorem white_read (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (t : ℝ≥0) (n : ℕ) :
    let G := part (layer T v n) t D K f b
    TendstoInMeasure P (fun k => (Bₙ k).scalar (G (U k)) T) atTop
      (WalshLine.scalar W T (G v) T) := by
  intro G
  obtain ⟨η,hη,hr⟩ := half_level 2 L
  have hs := layer_stop hv.1 n
  have hf₁ := (hv.1.stopped (zero_field P F T) hs).pred
  have hfin := cut_bound (P:=P) (T:=T) (fun _ => T) n hf₁ hη
  have hb₀ := part_bound (P:=P) (T:=T) hd hD hm hb hη (layer T v n) t v 0
  rw [part_zero,sub_zero] at hb₀
  have hl : Tendsto (fun k => energy P T η (onD D (diffAt (layer T v n) (U k) v)))
      atTop (𝓝 0) :=
    local_white_limit h hq hD hb hu hv (σ:=fun _ => T)
      (isStoppingTime_const F T) (ae_of_all _ fun _ => le_rfl) hη hr n
  apply moving h hq (fun k => part_mem hd hD hf hm hb (hu k).1 hs t)
    (part_mem hd hD hf hm hb hv.1 hs t)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top bound_fin
      (ne_top_of_le_ne_top hfin (domain_energy P T η D _))) hb₀
  have hlim := ENNReal.Tendsto.const_mul (a:=bound M L η T) hl (Or.inr bound_fin)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun k => part_bound hd hD hm hb hη _ _ (U k) v)


end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.white_layer
#print axioms OrderChain.StabilityB.white_read
