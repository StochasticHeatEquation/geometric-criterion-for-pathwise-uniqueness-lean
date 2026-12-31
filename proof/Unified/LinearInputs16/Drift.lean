import Unified.LinearInputs16.Base
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

/-- A jointly measurable version of the backward rows. This supplies
no norm estimate and no assertion about the convolution. -/
structure Rows (A : Heat) where
  kernel : Plane → Plane → ℝ
  meas : Measurable (Function.uncurry kernel)
  read : ∀ p : Plane, 0 < p.1 → kernel p =ᵐ[Clock.spaceTime p.1.toNNReal] backward A p

lemma reversed (p : Plane) {f g : Plane → ℝ} (h : f =ᵐ[volume] g) :
    ∀ᵐ q ∂Clock.spaceTime p.1.toNNReal, f (p.1-q.1,q.2) = g (p.1-q.1,q.2) := by
  have hr : MeasurePreserving (fun q : Plane => (p.1-q.1,q.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (volume.measurePreserving_sub_left p.1).prod (MeasurePreserving.id volume)
  exact ae_mono (time_le _) (hr.quasiMeasurePreserving.ae h)

def freeRows : Rows freeHeat where
  kernel p q := heatKernel (p.1-q.1) (p.2-q.2)
  meas := heatMeas.comp (measurable_fst.sub measurable_snd)
  read := by
    intro p hp
    have he := reversed p (Conv.atom_ae p.1.toNNReal 0 p.2)
    rw [spaceTime_eq] at he ⊢
    filter_upwards [he,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with q h hq
    change _ = Conv.atom p.1.toNNReal 0 p.2 (p.1-q.1,q.2)
    rw [h]
    simp only [NNReal.coe_zero,Real.coe_toNNReal p.1 hp.le,sub_lt_self _ hq.1,and_true,sub_zero]
    split
    · rfl
    · rename_i hn; rw [heatKernel,ite_eq_right hn]

lemma back_dom (A : Heat) (p : Plane) :
    ∀ᵐ q ∂Clock.spaceTime p.1.toNNReal,
      ‖backward A p q‖ ≤ heatKernel (p.1-q.1) (p.2-q.2) := by
  have hr : MeasurePreserving (fun q : Plane => (p.1-q.1,q.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (volume.measurePreserving_sub_left p.1).prod (MeasurePreserving.id volume)
  filter_upwards [ae_mono (time_le _) (hr.quasiMeasurePreserving.ae
      (A.dom p.1.toNNReal 0 p.2)), reversed p (Conv.atom_ae p.1.toNNReal 0 p.2)] with q h he
  refine h.trans ?_
  rw [he]
  simp only [NNReal.coe_zero,sub_zero]
  split
  · exact le_of_eq (Real.norm_of_nonneg (heatKernel_nonneg _ _))
  · rw [norm_zero]; exact heatKernel_nonneg _ _

theorem drift_bound (A : Heat) (hc : Multiplier F D c C) (hu : PredictableField F u)
    (ω : Ω) (hη : 0 < η) (T : ℝ≥0) :
    cost T η (drift A c u ω) ≤ ENNReal.ofReal (2*C/η) ^ 2 * cost T η (slice u ω) := by
  let g := fun q => ENNReal.ofReal C * ‖w (η/2) q * slice u ω q‖ₑ
  have hg : Measurable g := measurable_const.mul
    (((wm _).mul (slice_meas (show Tail.Pred F u from hu) ω)).eNorm)
  have he : 2*C/η = 1/(η/2) * C := by ring
  rw [he,ENNReal.ofReal_mul (by positivity),mul_pow,mul_assoc,cost,
    cost,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (n:=2) ENNReal.ofReal_ne_top)]
  have hpow : (fun q => ENNReal.ofReal C ^ 2 * ‖w (η/2) q * slice u ω q‖ₑ ^ 2) =
      (fun q => g q ^ 2) := by funext q; simp only [g,mul_pow]
  rw [hpow]
  apply schur (by positivity) hg
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have ht := Real.toNNReal_le_iff_le_coe.mpr hp.2
  have hle : Clock.spaceTime p.1.toNNReal ≤
      (volume : Measure Plane).restrict (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)) := by
    rw [spaceTime_eq]
    exact Measure.restrict_mono_set _ (fun _ h => ⟨h.1,h.2.trans (NNReal.coe_le_coe.mpr ht)⟩)
  unfold Unified.Group16Stop.drift
  rw [← integral_const_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (lintegral_mono' hle le_rfl))
  apply lintegral_mono_ae
  filter_upwards [back_dom A p] with q hq
  have hb := hc.bound q.1.toNNReal ω q.2
  change ‖slice c ω q‖ ≤ C at hb
  simp only [g,k,Prod.fst_sub,Prod.snd_sub,← ofReal_norm,norm_mul,Real.norm_of_nonneg (wp _ _).le]
  rw [← ENNReal.ofReal_mul hc.nonneg,← ENNReal.ofReal_mul
    (mul_nonneg (wp _ _).le (heatKernel_nonneg _ _)),wsub (η/2) p q]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ w (η/2) (p-q) * w (η/2) q *
        (heatKernel (p.1-q.1) (p.2-q.2) * (C * ‖slice u ω q‖)) := by
          have h1 := (wp (η/2) (p-q)).le
          have h2 := (wp (η/2) q).le
          gcongr
          exact heatKernel_nonneg _ _
    _ = _ := by ring

/-- Capping the input time by the current time preserves predictability.
The generator at zero uses both pieces of the event in F 0. -/
lemma pred_min (F : Filtration ℝ≥0 m) :
    @Measurable ((ℝ≥0 × Ω) × ℝ≥0) (ℝ≥0 × Ω)
      (F.predictable.prod inferInstance) F.predictable
      (fun p => (min p.1.1 p.2,p.1.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  rw [measurable_iff_comap_le]
  refine MeasurableSpace.comap_le_iff_le_map.2
    (measurableSpace_le_predictable_of_measurableSet ?_ ?_)
  · intro E hE
    have h1 := measurableSet_predictable_singleton_bot_prod (𝓕 := F) hE
    have h2 := measurableSet_predictable_Ioi_prod (𝓕 := F) hE
    simp only [MeasurableSpace.map_def]
    convert (h1.prod (MeasurableSet.univ (α := ℝ≥0))).union
      (h2.prod (measurableSet_singleton (⊥ : ℝ≥0))) using 1
    ext z
    simp only [mem_preimage,mem_prod,mem_singleton_iff,mem_union,mem_univ,mem_Ioi]
    rcases lt_or_eq_of_le (bot_le : (⊥ : ℝ≥0) ≤ z.1.1) with h|h
    · rcases le_total z.1.1 z.2 with h'|h'
      · rw [min_eq_left h']; grind
      · rw [min_eq_right h']; grind
    · rw [← h,min_eq_left bot_le]; simp
  · intro i E hE
    simp only [MeasurableSpace.map_def]
    convert (measurableSet_predictable_Ioi_prod (𝓕 := F) hE).prod
        (measurableSet_Ioi (a := i)) using 1
    ext z
    simp only [mem_preimage,mem_prod,mem_Ioi,lt_min_iff]
    tauto

def pot (R : Rows A) (T : ℝ≥0) (c u : ScalarField Ω) : ScalarField Ω :=
  fun t ω x => ∫ q : Plane, if q.1 ≤ (t:ℝ) then R.kernel (t,x) q *
    (c (min t q.1.toNNReal) ω q.2 * u (min t q.1.toNNReal) ω q.2) else 0 ∂Clock.spaceTime T

theorem pot_pred (R : Rows A) (T : ℝ≥0) (hc : PredictableField F c)
    (hu : PredictableField F u) : PredictableField F (pot R T c u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have ht : Measurable (fun z : ((ℝ≥0 × Ω) × ℝ) × Plane => (z.1.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F := F)).comp measurable_fst.fst)
  have hq : Measurable (fun z : ((ℝ≥0 × Ω) × ℝ) × Plane =>
      ((min z.1.1.1 z.2.1.toNNReal,z.1.1.2),z.2.2)) :=
    ((pred_min F).comp (measurable_fst.fst.prodMk
      (measurable_real_toNNReal.comp measurable_snd.fst))).prodMk measurable_snd.snd
  have hm := R.meas.comp ((ht.prodMk measurable_fst.snd).prodMk measurable_snd)
  exact ((Measurable.ite (measurableSet_le measurable_snd.fst ht)
    (hm.mul ((Measurable.comp hc hq).mul (Measurable.comp hu hq))) measurable_const).stronglyMeasurable.integral_prod_right'
      (ν := Clock.spaceTime T)).measurable

theorem pot_eq (R : Rows A) (T : ℝ≥0) (c u : ScalarField Ω) (ω : Ω) :
    slice (pot R T c u) ω =ᵐ[Clock.spaceTime T] drift A c u ω := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have he : (Clock.spaceTime T).restrict (Prod.fst ⁻¹' Iic p.1) = Clock.spaceTime p.1.toNNReal := by
    rw [spaceTime_eq,spaceTime_eq,Measure.restrict_restrict (measurable_fst measurableSet_Iic),
      Real.coe_toNNReal _ hp.1.le]
    congr 1
    ext q
    simp only [mem_inter_iff,mem_preimage,mem_Ioc,mem_Iic]
    grind [show p.1 ≤ (T:ℝ) from hp.2]
  unfold Unified.Group16Stop.drift
  simp only [Unified.Couple.Lip.slice,pot,Real.coe_toNNReal p.1 hp.1.le,Prod.mk.eta]
  let f := fun q : Plane => R.kernel p q * (c (min p.1.toNNReal q.1.toNNReal) ω q.2 *
    u (min p.1.toNNReal q.1.toNNReal) ω q.2)
  trans ∫ q, (Prod.fst ⁻¹' Iic p.1).indicator f q ∂Clock.spaceTime T
  · apply integral_congr_ae
    filter_upwards with q
    by_cases h : q.1 ≤ p.1
    · rw [ite_eq_left h, indicator_of_mem (show q ∈ Prod.fst ⁻¹' Iic p.1 from h)]
    · rw [ite_eq_right h, indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Iic p.1 from h)]
  rw [integral_indicator (measurable_fst measurableSet_Iic),he]
  unfold f
  apply integral_congr_ae
  have hs : ∀ᵐ q ∂Clock.spaceTime p.1.toNNReal, q.1 ≤ p.1 := by
    rw [← he]; exact ae_restrict_mem (measurable_fst measurableSet_Iic)
  filter_upwards [R.read p hp.1,hs] with q h hq
  simp only [h,min_eq_right (Real.toNNReal_mono hq)]

theorem pot_maps (R : Rows A) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    FieldL2 P F T (pot R T c u) := by
  have hp := pot_pred R T hc.pred hu.pred
  refine ⟨hp, ?_⟩
  filter_upwards [hu.mem] with ω h
  apply cost_mem (slice_meas (show Tail.Pred F _ from hp) ω) _ (show (0:ℝ)<1 by norm_num)
  rw [cost_congr (pot_eq R T c u ω)]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (cost_finite h (by norm_num)))
    (drift_bound A hc hu.pred ω (by norm_num) T)

end Unified.LinearInputs16

