import Unified.TailLayer
import Unified.TailStable
import Unified.ResolvePoissonFinite

/-! Scoped reuse from group 17 at 0e12affbc: Root16Layers, Root16RootMoment, Root16True. -/

/- Pinned from Local16/Layers.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/

/-! Upgrade convergence in probability to convergence in L¹ under the stable
tail envelope. The only moment required is the first moment of the clock
root, including at the endpoint where no higher moment is available. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local18.Reuse17.Root16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def layerBound (a : Index) (A : Ω → ℝ≥0∞) (P : Measure Ω) (t : ℝ) :=
  maximalConstant a * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (t ^ a.val)) ∂P

private theorem upper_layer {b w : ℝ} (hb : 1 < b) (hw : 0 < w) :
    (∫⁻ t in Ioi w, ENNReal.ofReal (w^b) / ENNReal.ofReal (t^b)) =
      ENNReal.ofReal ((b-1)⁻¹ * w) := by
  have hp : -b < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hp hw).const_mul (w^b)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi w)] (fun t => w^b * t^(-b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hw.trans ht
    change 0 ≤ w^b * t^(-b)
    positivity
  calc
    _ = ∫⁻ t in Ioi w, ENNReal.ofReal (w^b * t^(-b)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hw.trans ht
      rw [Real.rpow_neg ht'.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
        integral_Ioi_rpow_of_lt hp hw]
      congr 1
      rw [← mul_div_assoc,mul_neg,← Real.rpow_add hw, show b + (-b + 1) = 1 by ring,Real.rpow_one]
      rw [show -b + 1 = -(b-1) by ring,neg_div_neg_eq,div_eq_inv_mul]

private theorem layer_integral {b : ℝ} (hb : 1 < b) (v : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), min 1 (v / ENNReal.ofReal (t^b))) ≤
      ENNReal.ofReal (1+(b-1)⁻¹) * v ^ (1/b) := by
  have hp := zero_lt_one.trans hb
  have hd := sub_pos.mpr hb
  let w := v ^ (1 / b)
  have hwv : w^b = v := by
    rw [show w = v ^ (1/b) from rfl,← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
  change _ ≤ ENNReal.ofReal (1+(b-1)⁻¹) * w
  by_cases htop : w = ∞
  · rw [htop,ENNReal.mul_top (by positivity)]
    exact le_top
  by_cases hz : w = 0
  · rw [← hwv,hz,ENNReal.zero_rpow_of_pos hp]
    simp
  have hw := ENNReal.toReal_pos hz htop
  have he : v = ENNReal.ofReal (w.toReal^b) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hw.le hp.le,ENNReal.ofReal_toReal htop,hwv]
  rw [he,← Ioc_union_Ioi_eq_Ioi hw.le]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_mono (fun t => min_le_left (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))
    (lintegral_mono (fun t => min_le_right (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))).trans_eq ?_
  rw [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero,upper_layer hb hw,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,add_mul,one_mul]

theorem layerBound_finite {a : Index} {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ (1/a.val) ∂P) < ∞) :
    (∫⁻ t in Ioi (0:ℝ), layerBound a A P t) < ∞ := by
  let f := fun t : ℝ => fun ω => min 1 (A ω / ENNReal.ofReal (t^a.val))
  have hf : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    exact measurable_const.min ((hm.comp measurable_snd).div
      (measurable_fst.pow_const _).ennreal_ofReal)
  unfold layerBound
  rw [lintegral_const_mul' _ _ (maximalConstant_finite a).ne,
    lintegral_lintegral_swap hf.aemeasurable]
  refine ENNReal.mul_lt_top (maximalConstant_finite a) ?_
  refine lt_of_le_of_lt (lintegral_mono fun ω => layer_integral a.property.1 (A ω)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA

theorem layer_limit {a : Index} {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ (1/a.val) ∂P) < ∞) {Y : ℕ → Ω → ℝ}
    (hy : ∀ n, Measurable (Y n))
    (hb : ∀ n, ∀ t : ℝ, 0 < t → P {ω | t < |Y n ω|} ≤ layerBound a A P t)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun n => P {ω | t < |Y n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ‖Y n ω‖ₑ ∂P) atTop (𝓝 0) := by
  let R := fun n (t : ℝ) => P {ω | ENNReal.ofReal t < ‖Y n ω‖ₑ}
  have he (n : ℕ) {t : ℝ} (ht : 0 < t) : R n t = P {ω | t < |Y n ω|} := by
    simp only [R, Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hm' (n) : Measurable (R n) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hω =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hω
  have hv := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun _ => 0) (layerBound a A P) hm'
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (he n ht).le.trans (hb n t ht)) (layerBound_finite hm hA).ne
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hl t ht).congr'
      (Eventually.of_forall fun n => (he n ht).symm))
  rw [lintegral_zero] at hv
  exact hv.congr' (Eventually.of_forall fun n => (Tail.layer_strict (P := P) (hy n).eNorm).symm)

end Unified.Local18.Reuse17.Root16
end

/- Pinned from Local16/RootMoment.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/

/-! L¹ convergence of the original canonical primitives for a signed
stable integrand. Retain only the root moment of the amplitude clock. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local18.Reuse17.Root16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} {g : Ω × Point → ℝ}

def driver (H : Ω → ℝ≥0 → ℝ → ℝ) (z : Ω × Point) :=
  H z.1 z.2.1 z.2.2.1 * max z.2.2.2 0

theorem clock_meas (a : Index) (hh : MarkedPredictable F (driver H)) (T : ℝ≥0) :
    Measurable (amplitudeClock a H 0 T) := by
  have he : amplitudeClock a H 0 T = fun ω => (C a)⁻¹ * spent a (driver H) ω T := by
    funext ω
    unfold driver
    rw [spent_amplitude (H := H) a ω T (hh.measurable.comp measurable_prodMk_left),
      ← mul_assoc,ENNReal.inv_mul_cancel (C_pos a).ne' (C_lt_top a).ne,one_mul]
    rfl
  rw [he]
  exact measurable_const.mul ((spent_adapted hh a T).mono (F.le T) le_rfl)

theorem scaled_driver (a : Index) (hh : MarkedPredictable F (driver H))
    (T : ℝ≥0) (ω : Ω) {l : ℝ} (hl : 0 < l) :
    spent a (fun z => driver H z / l) ω T =
      C a * (amplitudeClock a H 0 T ω / ENNReal.ofReal (l ^ a.val)) := by
  let K := fun w s y => H w s y / l
  have he : (fun z => driver H z / l) = driver K := by
    funext z
    simp only [driver,K,div_mul_eq_mul_div]
  have hm : Measurable (fun p : Point => K ω p.1 p.2.1 * max p.2.2 0) := by
    change Measurable (fun p => driver K (ω,p))
    rw [← he]
    exact (hh.measurable.comp measurable_prodMk_left).div_const _
  rw [he]
  unfold driver
  rw [spent_amplitude (H := K) a ω T hm]
  have ha := (zero_lt_one.trans a.property.1).le
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl a.val)).ne'
  congr 1
  rw [amplitudeClock,div_eq_mul_inv,← lintegral_mul_const' _ _ hn]
  apply lintegral_congr
  intro s
  rw [← lintegral_mul_const' _ _ hn]
  apply lintegral_congr
  intro y
  rw [show K ω s y = H ω s y / l from rfl,Real.eNorm_eq_ofReal_abs,abs_div,abs_of_pos hl,
    ENNReal.ofReal_div_of_pos hl,ENNReal.div_rpow_of_nonneg _ _ ha,
    ENNReal.ofReal_rpow_of_nonneg hl.le ha,Real.eNorm_eq_ofReal_abs,div_eq_mul_inv]

theorem uniform_error_tail (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hh : MarkedPredictable F (driver H))
    (hd : ∀ z, |g z| ≤ |driver H z|) (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, l < |I t ω|} ≤ layerBound a (amplitudeClock a H 0 T) P l := by
  refine (hi.tail hp T hl).trans ?_
  unfold layerBound maximalConstant
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min ((min_le_left ..).trans (le_max_left ..)) ?_
  refine (min_le_right ..).trans (le_trans ?_ (mul_le_mul_left (le_max_right ..) _))
  rw [← scaled_driver a hh T ω hl]
  apply lintegral_mono
  intro p
  have hv : ‖g (ω,p) / l‖ₑ ≤ ‖driver H (ω,p) / l‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs,abs_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hd _) (abs_nonneg _))
  exact min_le_min (pow_le_pow_left₀ zero_le hv 2) hv

theorem error_tail (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hh : MarkedPredictable F (driver H))
    (hd : ∀ z, |g z| ≤ |driver H z|) (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | l < |I T ω|} ≤ layerBound a (amplitudeClock a H 0 T) P l := by
  refine le_trans ?_ (uniform_error_tail hi hp hh hd T hl)
  exact measure_mono (fun ω h => ⟨T,le_rfl,h⟩)

omit m in
theorem trunc_error (a : Index) (n : ℕ) (g : Ω × Point → ℝ) (z : Ω × Point) :
    |(trunc (exhaustion a) Nat.cast g n - g) z| ≤ |g z| := by
  rw [Pi.sub_apply,trunc]
  by_cases h : z.2 ∈ (exhaustion a n).carrier
  · rw [indicator_of_mem h]
    change |max (-(n:ℝ)) (min (n:ℝ) (g z)) - g z| ≤ |g z|
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    rw [abs_le]
    rcases le_total (g z) (n:ℝ) with h₁|h₁
    · rw [min_eq_right h₁]
      rcases le_total (-(n:ℝ)) (g z) with h₂|h₂
      · rw [max_eq_right h₂,sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
      · rw [max_eq_left h₂,abs_of_nonpos (by linarith : g z ≤ 0)]
        constructor <;> linarith
    · rw [min_eq_left h₁,max_eq_right (by linarith),abs_of_nonneg (hn.trans h₁)]
      constructor <;> linarith
  · rw [indicator_of_notMem h,zero_sub,abs_neg]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem window_compensated (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Compensated D g (D.value g) := by
  have hv : LocalOne a P g := fun _ => ae_of_all _ fun ω =>
    (Laplace.section_int h ω).integrableOn.hasFiniteIntegral
  exact ((D.canonical_iff g _).mp (D.converges_one h.pred hv)).compensated h.pred hv.localCost

omit [F.IsRightContinuous] in
theorem driver_adapted (hi : Compensated D g I) : Adapted F I := by
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  intro t S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (D.integral_adapted hi.localCost hi.predictable t hS)
  filter_upwards [he] with ω hw
  simp only [mem_preimage,hw t]

theorem canonical_l1 (hi : Compensated D (driver H) I) (T : ℝ≥0)
    (hc : (∫⁻ ω, amplitudeClock a H 0 T ω ^ (1/a.val) ∂P) < ∞) :
    Tendsto (fun n => ∫⁻ ω, ‖D.value (trunc (exhaustion a) Nat.cast (driver H) n) T ω -
      I T ω‖ₑ ∂P) atTop (𝓝 0) := by
  let u := trunc (exhaustion a) Nat.cast (driver H)
  have hu : Approx a F (driver H) u := canonical hi.predictable a
  refine layer_limit (clock_meas a hi.predictable T) hc
    (Y := fun n ω => D.value (u n) T ω - I T ω) ?_ ?_ ?_
  · intro n
    exact ((D.value_adapted (hu.finite n) T).sub (driver_adapted hi T)).mono (F.le T) le_rfl
  · intro n l hl
    have he := (window_compensated D (hu.finite n)).sub hi
    exact error_tail he.isIntegral he.predictable hi.predictable (trunc_error a n _) T hl
  · intro l hl
    have hv := (D.canonical_iff (driver H) I).mpr hi.isIntegral T l hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => bot_le) (fun _ => measure_mono (fun _ h => ⟨T,le_rfl,h⟩))

end Unified.Local18.Reuse17.Root16
end

/- Pinned from Local16/True.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/

/-! Transfer the conditional expectations of finite-window stochastic
integrals, for every event in the original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local18.Reuse17.Root16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} {g : Ω × Point → ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsRightContinuous] in
theorem window_martingale (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Martingale (D.value g) F P :=
  (D.process_martingale h.pred h.square).congr
    (fun t => (D.value_adapted h t).stronglyMeasurable) (fun t => (D.value_ae h t).symm)

theorem root_martingale (hi : Compensated D (driver H) I)
    (hc : ∀ T, (∫⁻ ω, amplitudeClock a H 0 T ω ^ (1/a.val) ∂P) < ∞) :
    Martingale I F P := by
  let u := trunc (exhaustion a) Nat.cast (driver H)
  have hu : Approx a F (driver H) u := canonical hi.predictable a
  have hm (n) := window_martingale D (hu.finite n)
  have ha := driver_adapted hi
  have hint (t) : Integrable (I t) P := by
    obtain ⟨n,hn⟩ := ((canonical_l1 hi t (hc t)).eventually
      (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have he : Integrable (D.value (u n) t - I t) P :=
      ⟨((hm n).integrable t).1.sub (ha.measurable (i := t)).aestronglyMeasurable,hn⟩
    simpa only [sub_sub_cancel] using ((hm n).integrable t).sub he
  have hv (t) (B : Set Ω) : Tendsto (fun n => ∫ ω in B, D.value (u n) t ω ∂P) atTop
      (𝓝 (∫ ω in B, I t ω ∂P)) :=
    tendsto_setIntegral_of_L1 _ (hint t).1
      (Eventually.of_forall fun n => (hm n).integrable t) (canonical_l1 hi t (hc t)) B
  refine ⟨fun t => (ha t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro B hB _
  exact tendsto_nhds_unique_of_eventuallyEq (hv s B) (hv t B)
    (Eventually.of_forall fun n => (hm n).setIntegral_eq hst hB)

end Unified.Local18.Reuse17.Root16
end
