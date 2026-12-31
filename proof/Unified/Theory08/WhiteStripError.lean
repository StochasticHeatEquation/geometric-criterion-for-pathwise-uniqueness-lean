import Unified.Theory08.WhiteStripErrorBase
import Unified.RenewDensity
import Unified.MildDensity

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Theory05.Walsh
open Unified.Gaussian Unified.Mild Unified.Local16 Unified.Theory01.WhiteSuccess
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory08.WhiteStrip

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {T : ℝ≥0} {φ : Mild.Family}
    {D B γ L M K N q R : ℝ} {A : ℝ →ᵇ ℝ} {S : Set ℝ}

/-- A bound on the first absolute moment, including integrability. -/
def Cost (Q : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable f Q ∧ (∫ ω, |f ω| ∂Q) ≤ c

theorem Cost.mono {f : Ω → ℝ} {c b : ℝ} (h : Cost Q f c) (he : c ≤ b) : Cost Q f b :=
  ⟨h.1,h.2.trans he⟩

theorem cost_of_norm {f : Ω → ℝ} {c : ℝ≥0∞} {b : ℝ}
    (hm : AEStronglyMeasurable f Q) (hc : c ≠ ∞) (hb : 0 ≤ b)
    (h : (∫⁻ ω, ‖f ω‖ₑ ∂Q) ≤ c * ENNReal.ofReal b) : Cost Q f (c.toReal * b) := by
  have ne := ENNReal.mul_ne_top hc (ENNReal.ofReal_ne_top (r := b))
  refine ⟨⟨hm,h.trans_lt (lt_top_iff_ne_top.mpr ne)⟩,?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hm]
  exact (ENNReal.toReal_mono ne h).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb])

def rootPrice (D B γ : ℝ) :=
  (ENNReal.ofReal ((B*2) ^ (2:ℝ)) * Weighted.holderC D 2 (2*γ)) ^ (1/2:ℝ)

theorem rootPrice_ne (D B : ℝ) (hg : γ < 1) : rootPrice D B γ ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Weighted.holderC_finite (by linarith) _ _))

omit m in
theorem Envelope.power (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ht : (T:ℝ) < 1) (hg : 0 < γ) (hg' : γ < 1) (u : Paths.Field Ω) (ω : Ω)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    ‖Gaussian.integrand γ u (Mild.onTime T φ) s.toNNReal ω y‖ₑ ^ (2:ℝ) ≤
      ENNReal.ofReal ((B*2) ^ (2:ℝ)) * (weighted D u ω (s,y) ^ (2*γ) *
        ENNReal.ofReal (Weighted.w D (s,y)) ^ (2-2*γ)) := by
  have hi : s.toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2.le⟩
  have hw : 0 ≤ Weighted.w D (s,y) := heatKernel_nonneg _ _
  have hv := NNReal.coe_nonneg (u s.toNNReal ω y)
  have hc : 0 ≤ B * 2 := by positivity
  have hφ : |φ s y| ≤ B*2*Weighted.w D (s,y) := by
    rw [mul_assoc]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((e.bound s ⟨hs.1.le,hs.2.le⟩ y).trans
        (mul_le_mul_of_nonneg_left (Weighted.third_weight hd hs.1.le (hs.2.trans ht).le y) hb))
  have hin : ‖Gaussian.integrand γ u (Mild.onTime T φ) s.toNNReal ω y‖ ≤
      B*2*Weighted.w D (s,y)*(u s.toNNReal ω y:ℝ)^γ := by
    rw [Gaussian.integrand,Mild.onTime,indicator_of_mem hi,Real.coe_toNNReal _ hs.1.le,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hv _)]
    exact mul_le_mul_of_nonneg_right hφ (Real.rpow_nonneg hv _)
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hin
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  simp only [weighted]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hv) (by positivity : 0 ≤ 2*γ),
    ENNReal.ofReal_rpow_of_nonneg hw (by linarith : 0 ≤ 2-2*γ),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hw hv) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _),Real.mul_rpow (mul_nonneg hc hw)
      (Real.rpow_nonneg hv _),Real.mul_rpow hc hw,← Real.rpow_mul hv,mul_comm γ (2:ℝ),
    mul_comm ((_ * _) ^ (2*γ)),Real.mul_rpow hw hv,← mul_assoc (_ ^ (2-2*γ)),
    ← Real.rpow_add' hw (by linarith : 2-2*γ+2*γ ≠ 0),sub_add_cancel,mul_assoc]

theorem Envelope.root (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ht : (T:ℝ) < 1) (hg : 0 < γ) (hg' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    Tail.clock 2 0 T (Gaussian.integrand γ u (Mild.onTime T φ)) ω ^ (1/2:ℝ) ≤
      (rootPrice D B γ * ENNReal.ofReal T ^ ((1-γ)/2)) *
        Weighted.l2 T (weighted D u ω) ^ γ := by
  have hm := weighted_meas hu D ω
  have hh := Weighted.holder_short (by linarith : 4 ≤ D) T.val_nonneg ht
    (le_refl (2:ℝ)) (by positivity : 0 < 2*γ) (by linarith) hm
  have hb' : Measurable (fun p => weighted D u ω p ^ (2*γ) *
      ENNReal.ofReal (Weighted.w D p) ^ (2-2*γ)) :=
    (hm.pow_const _).mul ((Weighted.measurable_w D).ennreal_ofReal.pow_const _)
  have hi : Tail.clock 2 0 T (Gaussian.integrand γ u (Mild.onTime T φ)) ω ≤
      ENNReal.ofReal ((B*2) ^ (2:ℝ)) * ∫⁻ p, weighted D u ω p ^ (2*γ) *
      ENNReal.ofReal (Weighted.w D p) ^ (2-2*γ) ∂Weighted.strip 0 T := by
    rw [Tail.clock,NNReal.coe_zero,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Weighted.strip,lintegral_prod _ hb'.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (e.power hd hb ht hg hg' u ω hs)
  have he : (0:ℝ) ≤ 1/2 := by norm_num
  apply (ENNReal.rpow_le_rpow (hi.trans (mul_le_mul_right hh _)) he).trans_eq
  unfold rootPrice
  simp only [ENNReal.mul_rpow_of_nonneg _ _ he,← ENNReal.rpow_mul,
    show 2*γ*(1/2) = γ by ring,show (1-2*γ/2)*(1/2) = (1-γ)/2 by ring]
  ac_rfl

def walshPrice (D B γ L : ℝ) :=
  ENNReal.ofReal (Tail.gaussConst 1) * (rootPrice D B γ * (1 + ENNReal.ofReal L))

variable [IsProbabilityMeasure Q] [F.IsComplete Q] [F.IsRightContinuous]

theorem walsh_cost (V : WhiteNoise Q F) (e : Envelope D B T φ)
    (hd : 16 ≤ D) (hb : 0 ≤ B) (ht : (T:ℝ) < 1) (hg : 0 < γ) (hg' : γ < 1)
    (hq : 1 < q) (hu : Paths.PredictableField F.predictable u) (h : Moment Q u D q L T)
    (ph : PredictableField F (Gaussian.integrand γ u (Mild.onTime T φ)))
    (lh : LocallySquareIntegrable Q (Gaussian.integrand γ u (Mild.onTime T φ))) :
    Cost Q (fun ω => Real.sqrt 2 * localIntegral V ph lh T ω)
      ((walshPrice D B γ L).toReal * (T:ℝ)^((1-γ)/2)) := by
  have hr : (∫⁻ ω, Weighted.l2 T (weighted D u ω) ^ γ ∂Q) ≤ 1 + ENNReal.ofReal L := by
    trans ∫⁻ ω, 1 + Weighted.l2 T (weighted D u ω) ^ q ∂Q
    · apply lintegral_mono
      intro ω
      rcases le_total (Weighted.l2 T (weighted D u ω)) 1 with hw|hw
      · exact (ENNReal.rpow_le_one hw hg.le).trans le_self_add
      exact (ENNReal.rpow_le_rpow_of_exponent_le hw (hg'.trans hq).le).trans le_add_self
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact add_le_add le_rfl h
  have hm : Measurable (fun ω => Real.sqrt 2 * localIntegral V ph lh T ω) :=
    measurable_const.mul (((localIntegral_spec V ph lh).2.2.1 T).measurable.mono (F.le T) le_rfl)
  have he := rootPrice_ne D B hg'
  have hn : walshPrice D B γ L ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top he
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩))
  apply cost_of_norm hm.aestronglyMeasurable hn (Real.rpow_nonneg T.val_nonneg _)
  have hp := Regular.white_moment V ph lh T (le_refl (1:ℝ))
  simp only [ENNReal.rpow_one,← Real.eNorm_eq_ofReal_abs] at hp
  have hx : 0 ≤ (1-γ)/2 := by linarith
  have hi := lintegral_mono (μ := Q) (fun ω => e.root hd hb ht hg hg' hu ω)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top he
    (ENNReal.rpow_ne_top_of_nonneg hx ENNReal.ofReal_ne_top))] at hi
  rw [← ENNReal.ofReal_rpow_of_nonneg T.val_nonneg hx]
  exact hp.trans ((mul_le_mul_right (hi.trans (mul_le_mul_right hr _)) _).trans_eq
    (by unfold walshPrice; ac_rfl))

end Unified.Theory08.WhiteStrip

namespace Unified.Theory08.WhiteStrip

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {T : ℝ≥0} {φ : Mild.Family}
    {D B γ L M K N q R : ℝ} {A : ℝ →ᵇ ℝ} {S : Set ℝ}

theorem inner_meas {f : Ω → ℝ × ℝ → ℝ} (hm : Measurable (Function.uncurry f)) :
    Measurable (fun p : Ω × ℝ => ∫ y, f p.1 (p.2,y)) := by
  have h : Measurable (fun p : (Ω × ℝ) × ℝ => f p.1.1 (p.1.2,p.2)) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem missed_meas (e : Envelope D B T φ) (hu : Paths.PredictableField F.predictable u)
    (A : ℝ →ᵇ ℝ) (N : ℝ) : Measurable (missed A T φ u N) := by
  have h := density_meas hu
  have hi : Measurable (Function.uncurry (high A φ u N)) :=
    Measurable.ite (measurableSet_lt measurable_const h)
      (((A.continuous.measurable.comp measurable_snd.snd).mul (e.meas.comp measurable_snd)).mul h)
      measurable_const
  exact measurable_const.mul ((inner_meas hi).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) (T:ℝ)))).measurable

def heightFactor (D K B R q : ℝ) := K * (B * heatKernel (D/3) 0) * R^q

theorem heightFactor_nonneg (D q : ℝ) (hk : 0 ≤ K) (hb : 0 ≤ B) (hr : 0 ≤ R) :
    0 ≤ heightFactor D K B R q :=
  mul_nonneg (mul_nonneg hk (mul_nonneg hb (heatKernel_nonneg _ _))) (Real.rpow_nonneg hr _)

omit m in
theorem high_point (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ht : (T:ℝ) < 1) (hn : 0 < N) (hq : 1 ≤ q) (hs : Function.support A ⊆ S)
    (hk : ‖A‖ ≤ K) (hr : 0 ≤ R)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w D (t,x))
    (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs' : s ∈ Ioo (0:ℝ) T) (x : ℝ) :
    ‖high A φ u N ω (s,x)‖ₑ ≤ ENNReal.ofReal (heightFactor D K B R q * N^(1-q)) *
      (weighted D u ω (s,x)^q * S.indicator (fun _ => (1:ℝ≥0∞)) x) := by
  by_cases hx : x ∈ S
  · by_cases hz : N < (u s.toNNReal ω x : ℝ)
    · let v := (u s.toNNReal ω x : ℝ)
      let U := Weighted.w D (s,x) * v
      have hv : 0 ≤ v := NNReal.coe_nonneg _
      have hU : 0 ≤ U := mul_nonneg (heatKernel_nonneg _ _) hv
      have hu : v ≤ R * U := (le_mul_of_one_le_left hv
        (hw s ⟨hs'.1.le,(hs'.2.trans ht).le⟩ x hx)).trans_eq (mul_assoc _ _ _)
      have hp := Control.high_power hn hz hq hu
      have hK := (norm_nonneg A).trans hk
      have h₀ := heatKernel_nonneg (D/3) 0
      have ha : |A x| ≤ K := by simpa only [Real.norm_eq_abs] using (A.norm_coe_le_norm x).trans hk
      have hf : |φ s x| ≤ B * heatKernel (D/3) 0 :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans ((e.bound s ⟨hs'.1.le,hs'.2.le⟩ x).trans
          (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by linarith) x) hb))
      rw [indicator_of_mem hx,mul_one,weighted,ENNReal.ofReal_rpow_of_nonneg hU
        (zero_le_one.trans hq),← ENNReal.ofReal_mul (mul_nonneg
          (heightFactor_nonneg D q hK hb hr) (Real.rpow_nonneg hn.le _)),
        Real.eNorm_eq_ofReal_abs,high,ite_eq_left hz,abs_mul,abs_mul,abs_of_nonneg hv]
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul (mul_le_mul ha hf (abs_nonneg _) hK) hp hv
        (mul_nonneg hK (mul_nonneg hb h₀))).trans_eq
      rw [Real.mul_rpow hr hU]
      unfold heightFactor U v
      ring
    · simp [high,hz]
  have ha : A x = 0 := not_ne_iff.mp fun he => hx (hs he)
  simp [high,ha]

def heightPrice (D K B R q : ℝ) (S : Set ℝ) :=
  ENNReal.ofReal (heightFactor D K B R q) * (volume S)^(1-q/2)

theorem heightPrice_ne (D K B R : ℝ) (hq : q < 2) (hS : IsCompact S) :
    heightPrice D K B R q S ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hS.measure_lt_top.ne)

theorem missed_path (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ht₀ : 0 < (T:ℝ)) (ht : (T:ℝ) < 1) (hn : 0 < N) (hq : 1 < q) (hq' : q < 2)
    (hS : IsCompact S) (hs : Function.support A ⊆ S) (hk : ‖A‖ ≤ K) (hr : 0 ≤ R)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w D (t,x))
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    ‖missed A T φ u N ω‖ₑ ≤ heightPrice D K B R q S *
      ENNReal.ofReal (N^(1-q) * (T:ℝ)^(-q/2)) * Weighted.l2 T (weighted D u ω)^q := by
  let U := weighted D u ω
  have hm := weighted_meas hu D ω
  have hv : Measurable (fun p : ℝ × ℝ => U p ^ q * S.indicator (fun _ => (1:ℝ≥0∞)) p.2) :=
    (hm.pow_const q).mul ((measurable_const.indicator hS.measurableSet).comp measurable_snd)
  have hh := Control.support_holder hS (zero_lt_one.trans hq) hq' hm T
  have hi : ‖∫ s in Ioc (0:ℝ) T, ∫ y, high A φ u N ω (s,y)‖ₑ ≤
      ENNReal.ofReal (heightFactor D K B R q * N^(1-q)) *
        ∫⁻ p, U p ^ q * S.indicator (fun _ => (1:ℝ≥0∞)) p.2 ∂Weighted.strip 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Weighted.strip,
      lintegral_prod _ hv.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono (high_point e hd hb ht hn hq.le hs hk hr hw u ω hs'))
  rw [missed,eNorm_mul,Real.eNorm_of_nonneg (inv_nonneg.mpr ht₀.le)]
  apply (mul_le_mul_right (hi.trans (mul_le_mul_right hh _)) _).trans_eq
  have he : ENNReal.ofReal (T:ℝ)⁻¹ * ENNReal.ofReal T ^ (1-q/2) =
      ENNReal.ofReal ((T:ℝ)^(-q/2)) := by
    rw [ENNReal.ofReal_rpow_of_pos ht₀,← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_neg_one,← Real.rpow_add ht₀,show (-1:ℝ)+(1-q/2) = -q/2 by ring]
  rw [heightPrice,ENNReal.ofReal_mul (heightFactor_nonneg D q ((norm_nonneg _).trans hk) hb hr),
    ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1-q/2),
    ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _),← he]
  ac_rfl

theorem missed_cost (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ht₀ : 0 < (T:ℝ)) (ht : (T:ℝ) < 1) (hn : 0 < N) (hq : 1 < q) (hq' : q < 2)
    (hS : IsCompact S) (hs : Function.support A ⊆ S) (hk : ‖A‖ ≤ K) (hr : 0 ≤ R)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w D (t,x))
    (hu : Paths.PredictableField F.predictable u) (h : Moment Q u D q L T) :
    Cost Q (missed A T φ u N)
      ((heightPrice D K B R q S * ENNReal.ofReal L).toReal * (N^(1-q) * (T:ℝ)^(-q/2))) := by
  have he := heightPrice_ne D K B R hq' hS
  apply cost_of_norm (missed_meas e hu A N).aestronglyMeasurable
    (ENNReal.mul_ne_top he ENNReal.ofReal_ne_top) (by positivity)
  have hi := lintegral_mono (μ := Q) (missed_path e hd hb ht₀ ht hn hq hq' hS hs hk hr hw hu)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top he ENNReal.ofReal_ne_top)] at hi
  exact (hi.trans (mul_le_mul_right h _)).trans_eq (by ac_rfl)

end Unified.Theory08.WhiteStrip

namespace Unified.Theory08.WhiteStrip

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {T : ℝ≥0} {φ : Mild.Family}
    {D B γ L M K N q R : ℝ} {A : ℝ →ᵇ ℝ} {S : Set ℝ}

/-- Use the density version only for joint measurability of the signed integral. -/
theorem laplace_meas (paths : Paths.PathData Q F 2 μ X u) (e : Envelope D B T φ) :
    AEStronglyMeasurable (laplace X T φ) Q := by
  let f := fun ω (z : ℝ × ℝ) => Mild.spaceDeriv φ z.1 z.2 * (u z.1.toNNReal ω z.2 : ℝ)
  have hm : Measurable (Function.uncurry f) :=
    (e.lap.comp measurable_snd).mul (density_meas paths.predictable)
  have hi : Measurable (fun ω => 1/2 * ∫ s in Ioc (0:ℝ) T, ∫ y, f ω (s,y)) :=
    measurable_const.mul ((inner_meas hm).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) (T:ℝ)))).measurable
  refine hi.aestronglyMeasurable.congr ?_
  filter_upwards [Mild.current_pair paths T] with ω hω
  exact congrArg (fun r : ℝ => 1/2*r) (integral_congr_ae
    (hω.mono fun s hs => (hs (Mild.spaceDeriv φ s)).symm))

theorem laplace_point (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B)
    (ν : FiniteMeasure ℝ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) :
    ‖pair ν (Mild.spaceDeriv φ s)‖ₑ ≤
      ENNReal.ofReal (2*B) * ENNReal.ofReal (pair ν (heatKernel (D/2))) := by
  have hi : Integrable (heatKernel (D/2)) ν.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable ν (show 0 < D/2 by linarith) 0
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*B),← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold pair
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with x
  have hw : heatKernel (D/3) x ≤ 2 * heatKernel (D/2) x := by
    simpa only [Weighted.w,sub_zero] using Weighted.third_weight hd (le_refl (0:ℝ)) zero_le_one x
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((e.bound s ⟨hs.1.le,hs.2⟩ x).trans ((mul_le_mul_of_nonneg_left hw hb).trans_eq (by ring)))

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

theorem heat_mean (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (hs : HasCompactSupport A) (hk : ‖A‖ ≤ K)
    (N : ℝ) (hd : 16 ≤ D) (ht : T ∈ Ioo (0:ℝ≥0) 1) (hm : pair μ (heatKernel D) ≤ M)
    {s : ℝ} (hs' : s ∈ Ioc (0:ℝ) T) :
    (∫⁻ ω, ENNReal.ofReal (pair (X s.toNNReal ω) (heatKernel (D/2)))
      ∂tilted W sol A hs N T) ≤ ENNReal.ofReal (Real.exp K * (2*M)) := by
  have ht' : (T:ℝ) < 1 := ht.2
  obtain ⟨_,_,_,h⟩ := Theory05.Walsh.Shift.white_tilted_borel_mean W sc reg sol A hs N
    (show T ∈ Ioc (0:ℝ≥0) 1 from ⟨ht.1,ht.2.le⟩)
  have hp : 0 < D/2 := by linarith
  have hbd : BddAbove (range (heatKernel (D/2))) :=
    ⟨heatKernel (D/2) 0,by rintro _ ⟨x,rfl⟩; exact heatKernel_le_at_zero hp x⟩
  obtain ⟨_,hi,_,hc,he⟩ := (h s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs'.2)).2
    (heatKernel (D/2)) (continuous_heatKernel hp).measurable (heatKernel_nonneg _) hbd
  have hs₀ : 0 < (s.toNNReal:ℝ) := by rw [Real.coe_toNNReal _ hs'.1.le]; exact hs'.1
  have hs₁ : (s.toNNReal:ℝ) < 1 := by
    rw [Real.coe_toNNReal _ hs'.1.le]
    exact hs'.2.trans_lt ht'
  have hm₀ : 0 ≤ M := (integral_nonneg (fun _ => heatKernel_nonneg _ _)).trans hm
  unfold tilted
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun _ => integral_nonneg (fun _ => heatKernel_nonneg _ _)))]
  exact ENNReal.ofReal_le_ofReal (he.trans ((mul_le_mul_of_nonneg_left
    (half_pair hd hs₀ hs₁ hm hc) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk) (by positivity))))

def heatPrice (K M B : ℝ) := ENNReal.ofReal (2*B) * ENNReal.ofReal (Real.exp K * (2*M))

theorem heat_cost (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (hs : HasCompactSupport A) (hk : ‖A‖ ≤ K)
    (N : ℝ) (hd : 16 ≤ D) (ht : T ∈ Ioo (0:ℝ≥0) 1) (hm : pair μ (heatKernel D) ≤ M)
    (hb : 0 ≤ B) (e : Envelope D B T φ)
    [IsProbabilityMeasure (tilted W sol A hs N T)]
    (paths : Paths.PathData (tilted W sol A hs N T) F 2 μ X u) :
    Cost (tilted W sol A hs N T) (laplace X T φ) ((heatPrice K M B).toReal * T) := by
  let Q := tilted W sol A hs N T
  have he : heatPrice K M B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply cost_of_norm (laplace_meas paths e) he T.val_nonneg
  obtain ⟨Y,hy,eq⟩ := Unified.Shift.path_version (fun t => (paths.adapted t).mono (F.le _) le_rfl)
    paths.cadlag
  let G := fun ω (s : ℝ) => ENNReal.ofReal (pair (Y s.toNNReal ω) (heatKernel (D/2)))
  have hg : Measurable (Function.uncurry G) :=
    (Theory05.Walsh.Shift.Borel.pair_meas
      (Y := fun z : Ω × ℝ => Y z.2.toNNReal z.1)
      (hy.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
      (continuous_heatKernel (show 0 < D/2 by linarith)).measurable (heatKernel_nonneg _)).ennreal_ofReal
  trans ENNReal.ofReal (2*B) * ∫⁻ ω, ∫⁻ s in Ioc (0:ℝ) T, G ω s ∂volume ∂Q
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [eq] with ω hω
    have hh : ‖(1:ℝ)/2‖ₑ ≤ 1 := by
      rw [Real.eNorm_of_nonneg (by norm_num),ENNReal.ofReal_le_one]; norm_num
    rw [laplace,eNorm_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_of_le_one_left' hh).trans
      ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    rw [hω]
    exact laplace_point e hd hb _ hst
  rw [lintegral_lintegral_swap hg.aemeasurable,heatPrice,mul_assoc]
  apply mul_le_mul_right
  trans ∫⁻ _ in Ioc (0:ℝ) T, ENNReal.ofReal (Real.exp K * (2*M))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    refine le_trans ?_ (heat_mean sc reg sol hs hk N hd ht hm hst)
    apply lintegral_mono_ae
    filter_upwards [eq] with ω hω
    simp only [G,hω,le_refl]
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact le_rfl

end Unified.Theory08.WhiteStrip

/-! White-noise short spatial control, last three analytic errors. The
tilted weighted moment is the input. No terminal-test identity is assumed. -/
namespace Unified.Theory08.WhiteStrip

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {T : ℝ≥0} {φ : Mild.Family}
    {D B γ L M K N q R : ℝ} {A : ℝ →ᵇ ℝ} {S : Set ℝ}

theorem Cost.combine {f g h : Ω → ℝ} {C a b c : ℝ} (hf : Cost Q f (C*a))
    (hg : Cost Q g (C*b)) (hh : Cost Q h (C*c)) :
    Cost Q (fun ω => f ω - g ω + h ω) (C * (a+c+b)) := by
  have hi : Integrable (fun ω => f ω - g ω + h ω) Q := (hf.1.sub hg.1).add hh.1
  refine ⟨hi,?_⟩
  have hb : Integrable (fun ω => |f ω| + |g ω| + |h ω|) Q :=
    (hf.1.abs.add hg.1.abs).add hh.1.abs
  refine (integral_mono hi.abs hb (fun ω => ?_)).trans ?_
  · exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hi' : Integrable (fun ω => |f ω| + |g ω|) Q := hf.1.abs.add hg.1.abs
  rw [integral_add hi' hh.1.abs,integral_add hf.1.abs hg.1.abs]
  exact (add_le_add (add_le_add hf.2 hg.2) hh.2).trans_eq (by ring)

def price (D K B R q γ M L : ℝ) (S : Set ℝ) :=
  max 1 (max (heatPrice K M B).toReal
    (max (heightPrice D K B R q S * ENNReal.ofReal L).toReal (walshPrice D B γ L).toReal))

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- The noise can be any instance on this same tilted space. In particular
one may use the noise chosen by the exponential-test identity. -/
def Estimates [IsProbabilityMeasure Q] [F.IsComplete Q] (V : WhiteNoise Q F)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (A : ℝ → ℝ) (φ : Mild.Family)
    (T : ℝ≥0) (γ q N C : ℝ) : Prop :=
  let H := Gaussian.integrand γ u (Mild.onTime T φ)
  ∃ (ph : PredictableField F H) (lh : LocallySquareIntegrable Q H),
    let J := fun ω => Real.sqrt 2 * localIntegral V ph lh T ω
    Cost Q (laplace X T φ) (C * T) ∧
    Cost Q (missed A T φ u N) (C * (N^(1-q) * (T:ℝ)^(-q/2))) ∧
    Cost Q J (C * (T:ℝ)^((1-γ)/2)) ∧
    Cost Q (fun ω => laplace X T φ ω - missed A T φ u N ω + J ω)
      (C * ((T:ℝ) + (T:ℝ)^((1-γ)/2) + N^(1-q) * (T:ℝ)^(-q/2)))

theorem estimates (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (hc : HasCompactSupport A)
    (hk : ‖A‖ ≤ K) (hd : 16 ≤ D) (ht : T ∈ Ioo (0:ℝ≥0) 1)
    (hn : 0 < N) (hq : q ∈ Ioo (1:ℝ) 2) (hm : pair μ (heatKernel D) ≤ M)
    (hS : IsCompact S) (hs : Function.support A ⊆ S) (hr : 0 ≤ R)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w D (t,x))
    [IsProbabilityMeasure (tilted W sol A hc N T)] [F.IsComplete (tilted W sol A hc N T)]
    (hQ : tilted W sol A hc N T ≪ P)
    (paths : Paths.PathData (tilted W sol A hc N T) F 2 μ X u)
    (V : WhiteNoise (tilted W sol A hc N T) F) (e : Envelope D B T φ)
    (h : Moment (tilted W sol A hc N T) u D q L T) :
    Estimates V X u A φ T γ q N (price D K B R q γ M L S) := by
  have ht₀ : 0 < (T:ℝ) := ht.1
  have ht₁ : (T:ℝ) < 1 := ht.2
  have hb : 0 ≤ B := by
    have hp := heatKernel_pos (show 0 < D/3 by linarith) 0
    apply le_of_mul_le_mul_right _ hp
    rw [zero_mul]
    exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (e.bound 0 ⟨le_rfl,T.val_nonneg⟩ 0)
  have good := e.good hd hb
  let H := Gaussian.integrand γ u (Mild.onTime T φ)
  have ph : PredictableField F H := Gaussian.predictable_integrand paths.predictable γ good.1
  have lh : LocallySquareIntegrable (tilted W sol A hc N T) H :=
    fun t => (sol.testLocal good t).filter_mono hQ.ae_le
  have h₁ := heat_cost sc reg sol hc hk N hd ht hm hb e paths
  have h₂ := missed_cost e hd hb ht₀ ht₁ hn hq.1 hq.2 hS hs hk hr hw paths.predictable h
  have h₃ := walsh_cost V e hd hb ht₁ (by linarith [sol.admissible.1]) sol.admissible.2
    hq.1 paths.predictable h ph lh
  let C := price D K B R q γ M L S
  have a : (heatPrice K M B).toReal ≤ C := le_trans (le_max_left ..) (le_max_right ..)
  have b : (heightPrice D K B R q S * ENNReal.ofReal L).toReal ≤ C :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have c : (walshPrice D B γ L).toReal ≤ C :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
  have h₁' := h₁.mono (mul_le_mul_of_nonneg_right a ht₀.le)
  have h₂' := h₂.mono (mul_le_mul_of_nonneg_right b (by positivity))
  have h₃' := h₃.mono (mul_le_mul_of_nonneg_right c (by positivity))
  exact ⟨ph,lh,h₁',h₂',h₃',h₁'.combine h₂' h₃'⟩

end Unified.Theory08.WhiteStrip

namespace Unified.Theory08
open WhiteStrip
universe w

/-- Choose a single error constant before the duration, height, start,
potential, probability space and tests. The time strip norm is undamped. -/
theorem white_strip_error_bounds {D γ q K B M L : ℝ} {S : Set ℝ}
    (hd : D = 32 ∨ D = 128) (_hg : 1/2 ≤ γ ∧ γ < 1)
    (hq : q ∈ Ioo (1:ℝ) 2) (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (W : WhiteNoise P F), Scalar W → ContinuousEnergy F P →
    ∀ (sol : Gaussian.Solution W γ μ X u), pair μ (heatKernel D) ≤ M →
    ∀ (A : ℝ →ᵇ ℝ) (hs : Function.support A ⊆ S), ‖A‖ ≤ K →
    ∀ (T : ℝ≥0) (N : ℝ), T ∈ Ioo (0:ℝ≥0) 1 → 0 < N →
      let hc : HasCompactSupport A :=
        hS.of_isClosed_subset isClosed_closure (closure_minimal hs hS.isClosed)
      let Q := tilted W sol A hc N T
      Moment Q u D q L T →
      ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧
        ∃ _hc : F.IsComplete Q, Paths.PathData Q F 2 μ X u ∧
          ∃ V : WhiteNoise Q F, V.value = Noise.value W (kernel A u γ N T) ∧
            ∀ φ : Mild.Family, Envelope D B T φ → Estimates V X u A φ T γ q N C := by
  have hd' : 16 ≤ D := by rcases hd with rfl|rfl <;> norm_num
  obtain ⟨R,hr,hw⟩ := Control.compact_weight hd' hS
  refine ⟨price D K B R q γ M L S,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro Ω m P pr F rc ic μ X u W sc reg sol hm A hs hk T N ht hn hc Q h
  obtain ⟨_,_,hq',hQ,hP,hc',paths,V,hv,_⟩ := short_weak W sc reg sol A.continuous hc N T
  refine ⟨hq',hQ,hP,hc',paths,V,hv,?_⟩
  intro φ e
  have hpr : IsProbabilityMeasure (tilted W sol A hc N T) := hq'
  have hcomp : F.IsComplete (tilted W sol A hc N T) := hc'
  exact estimates sc reg sol hc hk hd' ht hn hq hm hS hs hr hw hQ paths V e h

end Unified.Theory08
