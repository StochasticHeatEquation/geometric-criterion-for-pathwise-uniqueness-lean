import Actual.StableMean
import Unified.DotTakeover.SourceDrivers

/-! Centered backward tests under the first moment of the clock ROOT.
The two scalar integration inequalities are local adaptations of private
lemmas in Unified.TailLayer. For jumps the canonical error follows
Actual.StableMean, retaining the minimum inside the expectation. -/
open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Gaussian
  Unified.Stable Unified.Mild SHEClosed.Actual
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Source.Center
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {T : ℝ≥0}
    {α : Stable.Index} {D : MarkedPRM α P F} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ}

private theorem upper {w b : ℝ} (hw : 0 < w) (hb : 1 < b) :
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


private theorem stable_inner {b : ℝ} (hb : 1 < b) (w : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), min 1 (w^b / ENNReal.ofReal (t^b))) ≤
      ENNReal.ofReal (1+(b-1)⁻¹) * w := by
  have hp : 0 < b := by linarith
  have hd : 0 < b-1 := by linarith
  by_cases htop : w = ∞
  · rw [htop,ENNReal.mul_top (by positivity)]
    exact le_top
  by_cases hz : w = 0
  · simp [hz,ENNReal.zero_rpow_of_pos hp]
  have hw := ENNReal.toReal_pos hz htop
  have hw' : w^b = ENNReal.ofReal (w.toReal^b) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hw.le hp.le,ENNReal.ofReal_toReal htop]
  rw [hw',← Ioc_union_Ioi_eq_Ioi hw.le]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_mono (fun t => min_le_left (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))
    (lintegral_mono (fun t => min_le_right (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))).trans_eq ?_
  rw [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero,upper hw hb,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,add_mul,one_mul]


theorem tail_root {a : ℝ} (ha : 1 < a) {C : ℝ≥0∞} (hC : C ≠ ∞)
    {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hi : (∫⁻ ω, (A ω)^((1:ℝ)/a) ∂P) ≠ ∞)
    {Y : ℕ → Ω → ℝ} (hy : ∀ n, Measurable (Y n))
    (hc : ∀ l : ℝ, 0 < l → Tendsto (fun n => P {ω | l < |Y n ω|}) atTop (𝓝 0))
    (hb : ∀ n, ∀ l : ℝ, 0 < l → P {ω | l < |Y n ω|} ≤
      C * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (l^a)) ∂P) :
    Tendsto (fun n => ∫⁻ ω, ‖Y n ω‖ₑ ∂P) atTop (𝓝 0) := by
  let V (l : ℝ) (ω : Ω) := min 1 (A ω / ENNReal.ofReal (l^a))
  have mv : Measurable (Function.uncurry V) := by
    unfold V Function.uncurry
    exact measurable_const.min ((hm.comp measurable_snd).div
      (measurable_fst.pow_const _).ennreal_ofReal)
  let b := fun l => C * ∫⁻ ω, V l ω ∂P
  have bi : (∫⁻ l in Ioi (0:ℝ), b l) ≠ ∞ := by
    unfold b
    rw [lintegral_const_mul _ mv.lintegral_prod_right,
      lintegral_lintegral_swap mv.aemeasurable]
    refine ENNReal.mul_ne_top hC ?_
    have h := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=1+(a-1)⁻¹)) hi
    rw [← lintegral_const_mul _ (hm.pow_const _)] at h
    refine ne_top_of_le_ne_top h (lintegral_mono fun ω => ?_)
    have e := stable_inner ha (A ω ^ ((1:ℝ)/a))
    rw [← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ (zero_lt_one.trans ha).ne',
      ENNReal.rpow_one] at e
    simpa only [V,one_div] using e
  let R (n : ℕ) (l : ℝ) := P {ω | l < |Y n ω|}
  have hr (n : ℕ) : Antitone (R n) := fun _ _ h => measure_mono fun _ hx => h.trans_lt hx
  have hx (n : ℕ) : (∫⁻ ω, ‖Y n ω‖ₑ ∂P) = ∫⁻ l in Ioi (0:ℝ), R n l := by
    rw [Tail.layer_strict (hy n).eNorm]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro l hl
    unfold R
    simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mem_Ioi.mp hl).le]
  simp_rw [hx]
  rw [← lintegral_zero (α:=ℝ) (μ:=volume.restrict (Ioi 0))]
  apply tendsto_lintegral_of_dominated_convergence b (fun n => (hr n).measurable) _ bi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl using hc l hl
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl using hb n l hl

open Unified.BridgeScale

theorem jump_root_mean (hp : Tail.Pred F H)
    (he : (∫⁻ ω, (Tail.clock α.val 0 T H ω)^((1:ℝ)/α.val) ∂P) ≠ ∞)
    (hi : Compensated D (markedSlice (fun ω s y => H s ω y) 0 T univ) M)
    (hm : Measurable (M T)) :
    Integrable (M T) P ∧ ∀ B : Set Ω, MeasurableSet[F 0] B →
      (∫ ω in B, M T ω ∂P) = 0 := by
  let g := markedSlice (fun ω s y => H s ω y) 0 T univ
  let v := trunc (exhaustion α) Nat.cast g
  have ha : Approx α F g v := canonical hi.predictable α
  have m' (n : ℕ) := simple_mean D (ha.finite n) T
  let Y (n : ℕ) (ω : Ω) := D.value (v n) T ω - M T ω
  have hy (n : ℕ) : Measurable (Y n) := ((D.value_adapted (ha.finite n)).measurable (i:=T)).sub hm
  have hy' (l : ℝ) (hl : 0 < l) : Tendsto (fun n => P {ω | l < |Y n ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.canonical_iff g M).mpr hi.isIntegral T l hl) (fun _ => zero_le) ?_
    exact fun _ => measure_mono fun _ hw => ⟨T,le_rfl,hw⟩
  let C := max 1 (4 * BridgeScale.C α)
  have hC : C ≠ ∞ := (max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top (by norm_num) (C_lt_top α))).ne
  have bound (n) (l : ℝ) (hl : 0 < l) :
      P {ω | l < |Y n ω|} ≤ (25*C) *
        ∫⁻ ω, min 1 (Tail.clock α.val 0 T H ω / ENNReal.ofReal (l^α.val)) ∂P := by
    have hj := (simple_comp D (ha.finite n)).sub hi
    refine (measure_mono (fun ω hw => show ∃ t ≤ T, l < |(D.value (v n) - M) t ω| from
      ⟨T,le_rfl,hw⟩)).trans ((hj.isIntegral.tail hj.predictable T hl).trans ?_)
    rw [mul_assoc (25:ℝ≥0∞),← lintegral_const_mul' _ _ hC]
    apply mul_le_mul_right
    apply lintegral_mono
    intro ω
    have hx := spent_slice_le (a:=α) (H:=fun ω s y => H s ω y) hp univ 0 T ω hl
    rw [amplitudeClock_eq] at hx
    dsimp only
    rw [mul_min_of_nonneg _ _ (show 0 ≤ C from bot_le),mul_one]
    refine le_min ((min_le_left ..).trans (le_max_left ..)) ((min_le_right ..).trans ?_)
    refine le_trans ?_ (mul_le_mul_left (show 4 * BridgeScale.C α ≤ C from le_max_right ..) _)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hx 4)
    rw [spent,spent,← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro p
    change Stable.cost ((v n (ω,p) - g (ω,p))/l) ≤ 4 * Stable.cost (g (ω,p)/l)
    rw [sub_div]
    apply cost_diff _ le_rfl
    rw [abs_div,abs_div]
    exact div_le_div_of_nonneg_right (ha.dom n _) (abs_nonneg _)
  have hl := tail_root α.property.1 (ENNReal.mul_ne_top (by norm_num : (25:ℝ≥0∞) ≠ ∞) hC)
    (hp.clock α.val 0 T) he hy hy' bound
  constructor
  · obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<∞ by simp))).exists
    have iy : Integrable (Y n) P :=
      ⟨(hy n).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr hn⟩
    exact ((m' n).1.sub iy).congr (ae_of_all _ fun ω => by
      simp only [Pi.sub_apply,Y,sub_sub_cancel])
  intro B hB
  have hzero (n : ℕ) : (∫ ω in B, D.value (v n) T ω ∂P) = 0 := by
    let s := ha.finite n
    have mt := D.process_martingale s.pred s.square
    have eq := mt.setIntegral_eq (show 0 ≤ T from bot_le) hB
    rw [integral_congr_ae (ae_restrict_of_ae (D.process_zero s.pred s.square))] at eq
    rw [integral_congr_ae (ae_restrict_of_ae (D.value_ae s T)),← eq]
    simp
  have hlim := tendsto_integral_of_L1 (μ:=P.restrict B) (M T) hm.aestronglyMeasurable
    (Eventually.of_forall (fun n => (m' n).1.integrableOn))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun n => setLIntegral_le_lintegral B (fun ω => ‖Y n ω‖ₑ)))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero n).symm)

open ProbabilityTheory

theorem white_root_mean {W : WhiteNoise P F} (hp : PredictableField F H)
    (hi : LocallySquareIntegrable P H)
    (hw : ∀ s, s ∉ Ioc 0 T → ∀ ω y, H s ω y = 0)
    (he : (∫⁻ ω, (Tail.clock 2 0 T H ω)^((1:ℝ)/2) ∂P) ≠ ∞) :
    let Y := fun ω => Real.sqrt 2 * localIntegral W hp hi T ω
    Integrable Y P ∧ ∀ B : Set Ω, MeasurableSet[F 0] B → (∫ ω in B, Y ω ∂P) = 0 := by
  let I := localIntegral W hp hi
  have p : Tail.Pred F H := hp
  have hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞ := by
    filter_upwards [ae_lt_top ((p.clock 2 0 T).pow_const ((1:ℝ)/2)) he] with ω ho heq
    rw [heq,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at ho
    exact lt_irrefl _ ho
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨X,j⟩ := Tail.walsh_exists b W p hf
  have win : (fun s ω y => inner ℝ (1:ℝ) (Tail.window 0 T H s ω y)) = H := by
    funext s ω y
    by_cases hs : s ∈ Ioc 0 T
    · simp [Tail.window,hs]
    · simp [Tail.window,hs,hw s hs]
  have ej := j.scalarize 1
  rw [win] at ej
  obtain ⟨_,_,e⟩ := ej
  have eq : ∀ᵐ ω ∂P, ∀ s, X s ω = Real.sqrt 2 * I s ω := by
    simpa only [Real.inner_apply,mul_one,one_mul,I] using e
  let A := Tail.maximum 0 T X
  have ma : Measurable A := Tail.maximum_meas j.1 (fun ω => (j.2.1 ω).isCadlag) _ _
  have ia : (∫⁻ ω, A ω ∂P) ≠ ∞ := by
    have hb := j.gaussian_maximal_clock (G:=univ) MeasurableSet.univ (le_rfl : (1:ℝ) ≤ 1)
    simp only [Measure.restrict_univ,ENNReal.rpow_one] at hb
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he) hb
  have ir := integrable_toReal_of_lintegral_ne_top ma.aemeasurable ia
  have dom : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖Real.sqrt 2 * I s ω‖ ≤ (A ω).toReal := by
    filter_upwards [eq,j.zero,ae_lt_top ma ia] with ω eω zω hω s hs
    rw [← eω s]
    have hle : ‖X s ω‖ₑ ≤ A ω := by
      unfold A Tail.maximum
      refine le_iSup₂_of_le (s:ℝ) ⟨by simp,NNReal.coe_le_coe.mpr hs⟩ ?_
      simp [zω 0 le_rfl]
    simpa using ENNReal.toReal_mono hω.ne hle
  have spec := localIntegral_spec W hp hi
  have mt := spec.2.2.2.2
  let L := fun n => stoppedProcess I (energyStop H n)
  have ls (n : ℕ) (ω : Ω) : ∃ s ≤ T, L n T ω = I s ω := by
    let u := min (T : WithTop ℝ≥0) (energyStop H n ω)
    have hu : u ≠ ⊤ := (lt_of_le_of_lt (min_le_left ..) (WithTop.coe_lt_top T)).ne
    exact ⟨u.untopA,(WithTop.untopA_le_iff hu).mpr (min_le_left ..),rfl⟩
  have zero (n : ℕ) : L n 0 = 0 := by
    funext ω
    have h0 : ((0:ℝ≥0):WithTop ℝ≥0) ≤ energyStop H n ω := bot_le
    rw [show L n 0 ω = I 0 ω from stoppedProcess_eq_of_le h0]
    exact congrFun spec.2.1 ω
  constructor
  · exact ir.mono' (measurable_const.mul
      ((spec.2.2.1 T).measurable.mono (F.le T) le_rfl)).aestronglyMeasurable
      (dom.mono fun _ h => h T le_rfl)
  intro B hB
  have lv (n : ℕ) : (∫ ω in B, Real.sqrt 2 * L n T ω ∂P) = 0 := by
    have ez := (mt n).setIntegral_eq (show 0 ≤ T from bot_le) hB
    change (∫ ω in B, L n 0 ω ∂P) = (∫ ω in B, L n T ω ∂P) at ez
    rw [integral_const_mul,← ez,zero n]
    simp
  have ht : Tendsto (fun n => ∫ ω in B, Real.sqrt 2 * L n T ω ∂P) atTop
      (𝓝 (∫ ω in B, Real.sqrt 2 * I T ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (((mt n).integrable T).const_mul (Real.sqrt 2)).integrableOn.1)
      ir.integrableOn ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae dom] with ω hd
      obtain ⟨s,hs,es⟩ := ls n ω
      rw [es]
      exact hd s hs
    · filter_upwards [ae_restrict_of_ae (hi.isLocalizingSequence hp).tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
      rw [show L n T ω = I T ω from stoppedProcess_eq_of_le hn.le]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (lv n).symm)

theorem root_weight {a : ℝ} (ha : 0 < a)
    (hi : (∫⁻ ω, (Tail.clock a 0 T H ω)^((1:ℝ)/a) ∂P) ≠ ∞)
    {f : Test} (hf : Good f) :
    (∫⁻ ω, (Tail.clock a 0 T (weighted H f) ω)^((1:ℝ)/a) ∂P) ≠ ∞ := by
  obtain ⟨B,hB⟩ := hf.2
  let C := ENNReal.ofReal B ^ a
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top
  have hq := (one_div_pos.mpr ha).le
  have hD := ENNReal.rpow_ne_top_of_nonneg hq hC
  have e := ENNReal.mul_ne_top hD hi
  rw [← lintegral_const_mul' _ _ hD] at e
  refine ne_top_of_le_ne_top e (lintegral_mono fun ω => ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq]
  apply ENNReal.rpow_le_rpow _ hq
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro y
  change ‖weighted H f s.toNNReal ω y‖ₑ ^ a ≤ C * ‖H s.toNNReal ω y‖ₑ ^ a
  rw [weighted,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hB (s.toNNReal,y))) ha.le)
    le_rfl

theorem white {W : WhiteNoise P F} (h : WhiteData W H)
    (hi : (∫⁻ ω, (Tail.clock 2 0 T H ω)^((1:ℝ)/2) ∂P) ≠ ∞)
    {t : ℝ≥0} (ht : t ≤ T) : MeanZero P (F 0) t (h.noise T) := by
  intro f
  have hf : Good (backward t t f) := backward_good t t f
  have hw : ∀ s, s ∉ Ioc 0 T → ∀ ω y, weighted H (backward t t f) s ω y = 0 := by
    intro s hs ω y
    have hs' : s ∉ Ioc 0 t := fun e => hs ⟨e.1,e.2.trans ht⟩
    simp [weighted,backward,onTime,hs']
  have hl := white_root_mean (W:=W) (T:=T) (H:=weighted H (backward t t f))
    (pred_weight h.pred hf.1) (h.testLocal hf) hw (root_weight (by norm_num) hi hf)
  have hu : h.noise T (backward t t f) =ᵐ[P] fun ω =>
      Real.sqrt 2 * localIntegral W (pred_weight h.pred hf.1) (h.testLocal hf) T ω := by
    filter_upwards with ω
    simp only [WhiteData.noise,dite_eq_left hf]
  exact ⟨hl.1.congr hu.symm,fun B hB =>
    (integral_congr_ae (ae_restrict_of_ae hu)).trans (hl.2 B hB)⟩

theorem jump (D : MarkedPRM α P F) (hp : PredictableField F H)
    (hc : ∀ᵐ ω ∂P, amplitudeClock α (fun w t y => H t w y) 0 T ω < ∞)
    (hi : (∫⁻ ω, (Tail.clock α.val 0 T H ω)^((1:ℝ)/α.val) ∂P) ≠ ∞)
    {J : Test → Ω → ℝ}
    (e : ∀ f, Good f → ∃ I, Compensated D (marked H T f) I ∧ J f = I T)
    (t : ℝ≥0) : MeanZero P (F 0) t J := by
  intro f
  have hf := backward_good t t f
  obtain ⟨I,hi',he⟩ := e _ hf
  obtain ⟨L,hL,ad,_⟩ := D.exists_slice (H:=amplitude H (backward t t f))
    (pred_weight hp hf.1) MeasurableSet.univ (amplitude_fin hc hf)
  have hl := jump_root_mean (D:=D) (H:=weighted H (backward t t f))
    (pred_weight hp hf.1) (root_weight (zero_lt_one.trans α.property.1) hi hf) hL
    ((ad T).mono (F.le T) le_rfl)
  have hu : J (backward t t f) =ᵐ[P] L T := by
    rw [he]
    exact (hi'.unique hL).mono fun _ hw => hw T
  exact ⟨hl.1.congr hu.symm,fun B hB =>
    (integral_congr_ae (ae_restrict_of_ae hu)).trans (hl.2 B hB)⟩

variable {t : ℝ≥0} {q : ℝ} {X : Paths.Process Ω} {f : ℝ → ℝ≥0∞}
    (S : Kernel Ω Z)

theorem white_means {W : WhiteNoise P F} (h : WhiteData W H)
    (root : (∫⁻ ω, (Tail.clock 2 0 T H ω)^((1:ℝ)/2) ∂P) ≠ ∞)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) (w : Prefix S P X T (h.noise T))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun r => X r ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (hm : Measurable (X t)) (hq : 1 ≤ q)
    (hsq : (∫⁻ ω, S ω univ ^ q ∂P) < ∞) (hf : Measurable f) :
    let U := fun ω => ∫⁻ x, f x ∂(X t ω : Measure ℝ)
    (∫⁻ ω, U ω ∂P) = (∫⁻ ω, reward S t f ω ∂P) ∧
    condLExp (F 0) P U =ᵐ[P] condLExp (F 0) P (reward S t f) :=
  means S (h.on_tests T) fin w hc hi ht hm hq hsq (F.le 0) (white h root ht) hf

theorem jump_means (D : MarkedPRM α P F) (hp : PredictableField F H)
    (hclock : ∀ᵐ ω ∂P, amplitudeClock α (fun w s y => H s w y) 0 T ω < ∞)
    (root : (∫⁻ ω, (Tail.clock α.val 0 T H ω)^((1:ℝ)/α.val) ∂P) ≠ ∞)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω))
    (w : ∀ {r : ℝ≥0}, r ≤ T → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (marked H T (block 0 r φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
          pair (X r ω) φ = 1/2 * (∫ q in Ioc (0:ℝ) (r:ℝ), drift X φ ω q)
            + (I T ω + ∫ z, block 0 r φ z ∂S ω))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun r => X r ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (hm : Measurable (X t)) (hq : 1 ≤ q)
    (hsq : (∫⁻ ω, S ω univ ^ q ∂P) < ∞) (hf : Measurable f) :
    let U := fun ω => ∫⁻ x, f x ∂(X t ω : Measure ℝ)
    (∫⁻ ω, U ω ∂P) = (∫⁻ ω, reward S t f ω ∂P) ∧
    condLExp (F 0) P U =ᵐ[P] condLExp (F 0) P (reward S t f) := by
  obtain ⟨J,hj,e⟩ := jump_tests D hp hclock
  refine means S hj fin ?_ hc hi ht hm hq hsq (F.le 0) (jump D hp hclock root e t) hf
  intro r hr φ hp'
  obtain ⟨I,hI,hw⟩ := w hr hp'
  obtain ⟨L,hL,he⟩ := e _ (good_block 0 r hp')
  filter_upwards [hw,hL.unique hI] with ω hv hu
  rw [forced,he,hu T]
  exact hv

end SHEUnified.Group11.Source.Center
