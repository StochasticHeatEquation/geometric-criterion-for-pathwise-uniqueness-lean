import Actual.DensityEstimates
import Joint.Window
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem clock_mean (path : Paths.WeakData P F a μ X u) (γ t x z : ℝ) :
    (∫⁻ ω, incrementClock u a γ t x z ω ∂P) =
    ∫⁻ p, kernelPower a t x z p *
      (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞)^(a*γ) ∂P) ∂boxMeasure t := by
  have hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  unfold incrementClock
  rw [lintegral_lintegral_swap (by
    exact (((measurable_kernelPower a t x z).comp measurable_snd).mul
      (hu.coe_nnreal_ennreal.pow_const _)).aemeasurable)]
  apply lintegral_congr
  intro p
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

theorem gaussian_explicit (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < t) (hq : 2 ≤ q) :
    let K := predictC μ t (scaling 2 γ) γ (whiteBound γ q)
    0 ≤ K ∧ ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + z.1 ^ (-(1/2 : ℝ)))) := by
  have hq1 : 1 ≤ q := by linarith
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  have hc : 0 ≤ whiteBound γ q := ENNReal.toReal_nonneg
  exact ⟨predictC_nonneg μ ht _ _ hc,predictable_norm h.paths (gaussian_smoothed h hq1) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le hc hq1 t⟩

theorem stable_explicit (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < t) :
    let K := (2 * predictC μ t (scaling α.val γ) γ (jumpBound α γ (α.val*γ)))^(α.val*γ)
    0 ≤ K ∧ ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^(α.val*γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + z.1 ^ (-(α.val*γ) / 2))) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hj := (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling α.val γ := div_pos (by linarith [α.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound α γ (α.val*γ) := ENNReal.toReal_nonneg
  let K := predictC μ t (scaling α.val γ) γ (jumpBound α γ (α.val*γ))
  have hK : 0 ≤ K := predictC_nonneg μ ht _ _ hc
  change 0 ≤ (2*K)^(α.val*γ) ∧ _
  refine ⟨by positivity,?_⟩
  have hs : ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ), 0 < z.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun _ hz => hz.1
  filter_upwards [hs,predictable_norm h.paths (stable_smoothed h hj hj') hk hg0
    h.admissible.2.le hc hj t] with z hz h'
  exact stable_power hz (zero_lt_one.trans_le hj) hK h'

def jumpDiffC (α : Stable.Index) (γ t H : ℝ) (μ : FiniteMeasure ℝ) :=
  (2 * predictC μ t (scaling α.val γ) γ (jumpBound α γ (α.val*γ)))^(α.val*γ) *
    |timeConstant t α.val (α.val*γ/2) H (Spatial.C α.val)|

def whiteDiffC (γ t q : ℝ) (μ : FiniteMeasure ℝ) :=
  (predictC μ t (scaling 2 γ) γ (whiteBound γ q))^(2*γ) * (2:ℝ)^(2*γ) * |endpointC t γ|

theorem stable_clock (hsol : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < t) (hH : 0 < H) (hH' : H < min 1 ((3-α.val)/α.val)) :
    let C := jumpDiffC α γ t H μ
    0 ≤ C ∧ ∀ x z,
      (∫⁻ ω, incrementClock u α.val γ t x z ω ∂P) ≤ ENNReal.ofReal (C * |x-z|^(H*α.val)) := by
  let K := (2 * predictC μ t (scaling α.val γ) γ (jumpBound α γ (α.val*γ)))^(α.val*γ)
  obtain ⟨hK,h⟩ := stable_explicit hsol ht
  obtain ⟨ha,ha'⟩ := α.property
  have hg' := hsol.admissible.2
  let b := α.val*γ/2
  have hb : b < 1 := by
    unfold b
    have := mul_lt_mul_of_pos_left hg' (zero_lt_one.trans ha)
    linarith
  let D := timeConstant t α.val b H (Spatial.C α.val)
  change 0 ≤ K * |D| ∧ _
  refine ⟨mul_nonneg hK (abs_nonneg _),fun x z => ?_⟩
  unfold jumpDiffC
  rw [clock_mean hsol.paths, mul_assoc, ENNReal.ofReal_mul hK]
  apply le_trans _ (mul_le_mul_right
    (weighted_kernel ha.le (x:=x) (z:=z) (b:=b) (t:=t) (D:=|D| * |x-z|^(H*α.val))
      ⟨(weighted_strict ht hb ha hH hH' x z).1,
        (weighted_strict ht hb ha hH hH' x z).2.trans
          (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))⟩) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with p hp
  have hp' := hp
  rw [ENNReal.ofReal_mul hK,neg_div] at hp'
  rw [mul_left_comm]
  exact mul_le_mul_right hp' _

theorem gaussian_clock (hsol : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (hq : 2 ≤ q) :
    let D := whiteDiffC γ t q μ
    0 ≤ D ∧ ∀ x z,
      (∫⁻ ω, incrementClock u 2 γ t x z ω ^ (q/2) ∂P) ^ (1/(q/2) : ℝ) ≤
        ENNReal.ofReal (D * |x-z|) := by
  let K := predictC μ t (scaling 2 γ) γ (whiteBound γ q)
  obtain ⟨hK,h⟩ := gaussian_explicit hsol ht hq
  obtain ⟨hg,hg'⟩ := hsol.admissible
  have hg0 : 0 < γ := by linarith
  change 0 ≤ K at hK
  let D := K^(2*γ) * (2:ℝ)^(2*γ)
  have hd : 0 ≤ D := by unfold D; positivity
  change 0 ≤ D * |endpointC t γ| ∧ _
  refine ⟨by positivity, fun x z => ?_⟩
  change _ ≤ ENNReal.ofReal (D * |endpointC t γ| * |x-z|)
  let W := fun p : ℝ × ℝ => ENNReal.ofReal (weight γ p.1)
  have hm : Measurable W := by unfold W weight; fun_prop
  let L := fun p => kernelPower 2 t x z p * W p
  have hl : Measurable L := (measurable_kernelPower _ _ _ _).mul hm
  let ν := (boxMeasure t).withDensity L
  have hn : ν univ ≤ ENNReal.ofReal (|endpointC t γ| * |x-z|) := by
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (weighted_kernel (by norm_num) (weighted_two ht hg0.le hg' x z)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hn ENNReal.ofReal_lt_top⟩
  let f := fun (ω : Ω) (p : ℝ × ℝ) => (u p.1.toNNReal ω p.2 : ℝ≥0∞)
  have hf : Measurable (Function.uncurry f) :=
    ((predictable_measurable F hsol.paths.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)).coe_nnreal_ennreal
  let g := fun ω p => f ω p ^ (2*γ) / W p
  have hgm : Measurable (Function.uncurry g) := (hf.pow_const _).div (hm.comp measurable_snd)
  have hs : ∀ᵐ p ∂boxMeasure t, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono fun _ hp => hp.1
  have he (ω) : incrementClock u 2 γ t x z ω = ∫⁻ p, g ω p ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hl
      (show Measurable (g ω) from hgm.comp (measurable_const.prodMk measurable_id))]
    apply lintegral_congr_ae
    filter_upwards [hs] with p hp
    change _ = kernelPower 2 t x z p * W p * (f ω p ^ (2*γ) / W p)
    rw [mul_assoc, ENNReal.mul_div_cancel (show W p ≠ 0 from
      ENNReal.ofReal_ne_zero_iff.mpr (by unfold weight; positivity)) ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [mul_assoc,ENNReal.ofReal_mul hd]
  apply le_trans _ (mul_le_mul_right hn _)
  apply integrated_power ν (by linarith : 1 ≤ q/2) g hgm
  apply (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous (boxMeasure t) L))
  filter_upwards [hs,h] with p hp h'
  exact normalized_power hq hg0 hg' hp hK (f:=fun ω => f ω p)
    (hf.comp (measurable_id.prodMk measurable_const)) h'

end SHEClosed.Actual.Regularity
