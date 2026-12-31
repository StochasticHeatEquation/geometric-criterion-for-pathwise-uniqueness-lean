import Unified.DotTakeover.WindowHolder05

/-! Original weighted convolution. Both driver branches use their own W or D
    throughout. No assumption on the expectation of the unstopped clock. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.ShortInput05
open ClockRoot HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u b : Paths.Field Ω}
  {a γ x D j : ℝ} {δ t : ℝ≥0} {L : ClockRoot.Driver P F a} {c : Scheme a}
  {A : Restrict.Reader} {M : ℝ≥0∞} {J N : ℝ≥0 → Ω → Conv.Space}

def radius : ℝ≥0∞ := ENNReal.ofReal (Local17.Short.factor 2 * 4) ^ (1/2:ℝ)
theorem radius_finite : radius ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ENNReal.ofReal_ne_top

theorem bounded_strip (hD : 1+(δ:ℝ) ≤ D) (x : ℝ) (ht : t ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Restrict.strip t, |w D x p| ≤ C := by
  refine ⟨1,zero_le_one,fun p hp => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ w D x p from heatKernel_nonneg _ _)]
  exact w_le hD (hp.1.2.le.trans (NNReal.coe_le_coe.mpr ht)) x

private theorem causal_read (hA : Restrict.Cut δ (w D x) A) (t : ℝ≥0) (z : ℝ) :
    ⇑(A (Conv.atom δ t z)) =ᵐ[volume]
      (Ioo (t:ℝ) (δ:ℝ) ×ˢ (univ : Set ℝ)).indicator (Local17.Short.causal D x t z) := by
  filter_upwards [hA (Conv.atom δ t z),Conv.atom_ae δ t z] with p hp he
  rw [hp,he]
  by_cases h : (t:ℝ) < p.1 ∧ p.1 < δ
  · have hs : p ∈ Restrict.strip δ := ⟨⟨t.val_nonneg.trans_lt h.1,h.2⟩,trivial⟩
    have hi : p ∈ Ioo (t:ℝ) (δ:ℝ) ×ˢ (univ : Set ℝ) := ⟨h,trivial⟩
    rw [indicator_of_mem hi,indicator_of_mem hs,ite_eq_left h,← neg_sub p.2 z,heatKernel_neg]
    rfl
  · have hi : p ∉ Ioo (t:ℝ) (δ:ℝ) ×ˢ (univ : Set ℝ) := fun hh => h hh.1
    rw [indicator_of_notMem hi,ite_eq_right h,mul_zero]

private theorem causal_integral (hA : Restrict.Cut δ (w D x) A) (t : ℝ≥0) (z : ℝ) :
    (∫⁻ p, ‖A (Conv.atom δ t z) p‖ₑ ^ (2:ℝ)) =
    (∫⁻ p, ENNReal.ofReal (Local17.Short.causal D x t z p) ^ (2:ℝ)
      ∂Local17.Short.strip t δ) := by
  have he : Local17.Short.strip t δ =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (t:ℝ) (δ:ℝ) ×ˢ (univ : Set ℝ)) := by
    rw [Local17.Short.strip,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,
      Measure.restrict_univ]
  rw [he,← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  apply lintegral_congr_ae
  filter_upwards [causal_read hA t z] with p hp
  rw [hp]
  by_cases h : p ∈ Ioo (t:ℝ) (δ:ℝ) ×ˢ (univ : Set ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,← ofReal_norm,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ Local17.Short.causal D x t z p from
        mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
  · rw [indicator_of_notMem h,indicator_of_notMem h,eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]

theorem weighted_atom (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D)
    (hA : Restrict.Cut δ (w D x) A) (ht : t ≤ δ) (z : ℝ) :
    ‖A (Conv.atom δ t z)‖ₑ ≤ radius * ENNReal.ofReal (w D x (t,z)) := by
  have hu : (δ:ℝ) - 0 ≤ 1 := by rw [sub_zero]; exact hδ
  have h := Local17.Short.causal_sq x (show 1 ≤ D-(δ:ℝ) by linarith)
    (show (0:ℝ) ≤ (t:ℝ) from t.val_nonneg) (NNReal.coe_le_coe.mpr ht) hu z
  have hw : 0 ≤ w D x (t,z) := heatKernel_nonneg _ _
  have hc : 0 ≤ Local17.Short.factor 2 * 4 := by unfold Local17.Short.factor; positivity
  have hh : ((δ:ℝ)-0)^(1/2:ℝ) ≤ 1 :=
    Real.rpow_le_one (by simp) hu (by norm_num)
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.memLp _).aestronglyMeasurable,ENNReal.toReal_ofNat,causal_integral hA]
  refine (ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hh) (sq_nonneg _))))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  change ENNReal.ofReal (Local17.Short.factor 2 * 4 * (w D x (t,z))^2) ^ (1/2:ℝ) = _
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hw,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.rpow_two,← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one]
  rfl

theorem weighted_start (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D)
    (hA : Restrict.Cut δ (w D x) A) (μ : FiniteMeasure ℝ) :
    ‖A (Conv.init δ μ)‖ₑ ≤ radius * ENNReal.ofReal (evolve μ D x) := by
  have hδ0 : (0:ℝ) ≤ (δ:ℝ) := NNReal.coe_nonneg _
  have hd : 0 < D := by linarith [hD, hδ0]
  rw [Conv.init,← A.integral_comp_comm (Conv.atom_integrable δ 0 μ),evolve,
    ofReal_integral_eq_lintegral_ofReal (slice_integrable μ hd x)
      (ae_of_all _ fun _ => heatKernel_nonneg _ _),
    ← lintegral_const_mul' _ _ radius_finite]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
  simpa only [w,NNReal.coe_zero,sub_zero] using weighted_atom hδ hD hA (show 0 ≤ δ from bot_le) z

def weighted (A : Restrict.Reader) (δ : ℝ≥0) (a : ℝ) (b : Paths.Field Ω) (M : ℝ≥0∞)
    (s : ℝ≥0) (ω : Ω) (z : ℝ) : Conv.Space := A (input δ a b M s ω z)

theorem weighted_pred [F.IsRightContinuous] (A : Restrict.Reader)
    (hb : Paths.PredictableField F.predictable b) :
    Tail.Pred F (weighted A δ a b M) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact A.continuous.measurable.comp (input_pred (T:=δ) (m:=M) (a:=a) hb)

theorem weighted_match (hA : Restrict.Cut δ (w D x) A) :
    Restrict.Match δ (hit δ a b M) (w D x) (Conv.integrand δ 1 b) (weighted A δ a b M) := by
  intro s hs ht ω z
  filter_upwards [read_match (v:=b) (a:=a) (m:=M) s hs ht ω z,
    hA (input δ a b M s ω z)] with p hp he h
  refine ⟨(hp h).1,?_⟩
  rw [weighted,he,indicator_of_mem h,(hp h).2,one_mul]
  split <;> simp

private theorem weighted_point (ha : 0 < a) (hδ : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hA : Restrict.Cut δ (w D x) A)
    (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (δ:ℝ)) (z : ℝ) :
    ‖A (Conv.integrand δ 1 b s.toNNReal ω z)‖ₑ ^ a ≤
      radius ^ a * cost a D x b ω (s,z) := by
  have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have h := weighted_atom hδ hD hA ht z
  rw [Real.coe_toNNReal _ hs.1.le] at h
  have hw : 0 ≤ w D x (s,z) := heatKernel_nonneg _ _
  have hb : 0 ≤ (b s.toNNReal ω z : ℝ) := NNReal.coe_nonneg _
  rw [Conv.integrand,Real.rpow_one,map_smul,← ofReal_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hb,ENNReal.ofReal_mul hb,ofReal_norm,cost]
  dsimp only
  rw [abs_of_nonneg (mul_nonneg hw hb),← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hb) ha.le,
    ENNReal.ofReal_mul hw]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right h _) ha.le).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  congr 1
  ac_rfl

theorem weighted_clock (ha : 0 < a) (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D)
    (hA : Restrict.Cut δ (w D x) A) (hb : Paths.PredictableField F.predictable b)
    (ω : Ω) :
    Tail.clock a 0 δ (weighted A δ a b M) ω ≤ radius^a * budget δ a D x b M ω := by
  have hk := ENNReal.rpow_ne_top_of_nonneg ha.le radius_finite
  let d := hit δ a b M ω
  have ht : d ≤ δ := hit_le ω
  have hr : Measurable (fun p : ℝ × ℝ => (b p.1.toNNReal ω p.2 : ℝ)) :=
    ((read_meas hb).comp (measurable_prodMk_left (x:=ω))).ennreal_toReal
  have hm : Measurable (cost a D x b ω) :=
    (((w_meas D x).mul hr).norm.pow_const a).ennreal_ofReal
  rw [Tail.clock,NNReal.coe_zero,budget,Clock.spaceTime,lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ hk,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (d:ℝ)
  · have hs' : s ∈ Ioc (0:ℝ) (δ:ℝ) := ⟨hs.1,hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩
    have he : 0 < s.toNNReal ∧ s.toNNReal ≤ hit δ a b M ω :=
      ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    rw [indicator_of_mem hs',indicator_of_mem hs]
    try dsimp only
    rw [← lintegral_const_mul' _ _ hk]
    apply lintegral_mono
    intro z
    simp only [weighted,input,ite_eq_left he]
    exact weighted_point ha hδ hD hA ω hs' z
  rw [indicator_of_notMem hs]
  by_cases hs' : s ∈ Ioc (0:ℝ) (δ:ℝ)
  · have he : ¬ (0 < s.toNNReal ∧ s.toNNReal ≤ hit δ a b M ω) :=
      fun e => hs ⟨hs'.1, Real.toNNReal_le_iff_le_coe.mp e.2⟩
    simp only [indicator_of_mem hs',weighted,input,ite_eq_right he,map_zero,eNorm_zero,
      ENNReal.zero_rpow_of_pos ha,lintegral_zero,le_refl]
  rw [indicator_of_notMem hs']

variable [F.IsComplete P] [F.IsRightContinuous]

theorem weighted_agreement (hD : 1+(δ:ℝ) ≤ D) (hA : Restrict.Cut δ (w D x) A)
    (hb : Paths.PredictableField F.predictable b)
    (hf : ∀ᵐ ω ∂P, accrued a b ω δ ≠ ∞)
    (hk : ∀ᵐ ω ∂P, Tail.clock a 0 δ (weighted A δ a b M) ω ≠ ∞)
    (j : L.Integral Conv.basis δ (Conv.integrand δ 1 b) J)
    (k : L.Integral Conv.basis δ (weighted A δ a b M) N) (μ : FiniteMeasure ℝ) :
    ∀ᵐ ω ∂P, Restrict.Before (hit δ a b M) (w D x) (U δ μ J)
        (fun ξ => A (Conv.init δ μ) + N δ ξ) ω := by
  have hbd : Restrict.BoundedEarly δ (w D x) :=
    fun _ _ ht => bounded_strip hD x ht.le
  have hstart : Restrict.Start P δ (w D x)
      (fun _ => Conv.init δ μ) (fun _ => A (Conv.init δ μ)) (U δ μ J) J := by
    refine ae_of_all _ fun ω => ⟨rfl,?_⟩
    filter_upwards [hA (Conv.init δ μ)] with z hz hs
    rw [hz,indicator_of_mem hs]
  cases L with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    obtain ⟨_,_,k⟩ := k
    exact Restrict.walsh (hit_stop hb) (ae_of_all _ hit_le) (w_meas D x)
      hbd hstart (weighted_match hA) j k
  | @marked α D' =>
    have hf' : ∀ᵐ ω ∂P, Tail.clock α.val 0 δ (Conv.integrand δ 1 b) ω ≠ ∞ := by
      filter_upwards [hf] with ω hw
      apply Conv.integrand_clock hb (zero_lt_one.trans α.property.1)
      rw [mul_one]
      exact hw
    exact Restrict.jump (ae_of_all _ hit_le) (w_meas D x) hbd hstart (weighted_match hA)
      (Conv.integrand_pred hb δ 1) hf' (weighted_pred A hb) hk j k

theorem weighted_norm (hr : ∀ᵐ ω ∂P, Conv.Represents δ μ u J ω)
    (h : ∀ᵐ ω ∂P, Restrict.Before (hit δ a b M) (w D x) (U δ μ J)
        (fun ξ => A (Conv.init δ μ) + N δ ξ) ω) :
    ∀ᵐ ω ∂P, heatEnergy D x u (hit δ a b M ω) ω ^ (1/2:ℝ) ≤
        ‖A (Conv.init δ μ)‖ₑ + ‖N δ ω‖ₑ := by
  filter_upwards [hr,h] with ω hw hp
  refine le_trans ?_ (eNorm_add_le (A (Conv.init δ μ)) (N δ ω))
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.memLp _).aestronglyMeasurable,ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold heatEnergy
  rw [strip_eq]
  refine le_trans ?_ (lintegral_mono' (show (volume : Measure (ℝ × ℝ)).restrict
    (ClockRoot.strip (hit δ a b M ω)) ≤ volume from Measure.restrict_le_self) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae hp,ae_restrict_of_ae hw.2.1] with p hmem h1 h2
  have ht : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (δ:ℝ) :=
    ⟨hmem.1.1,hmem.1.2.le.trans (NNReal.coe_le_coe.mpr (hit_le ω))⟩
  have hn : 0 ≤ w D x p := heatKernel_nonneg _ _
  rw [h1 hmem, U, ← h2, Conv.field,indicator_of_mem ht,← ofReal_norm,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hn (NNReal.coe_nonneg _)),ENNReal.ofReal_mul hn,
    ENNReal.ofReal_coe_nnreal,ENNReal.rpow_two]
  exact le_rfl

def noiseConstant (a j : ℝ) : ℝ≥0∞ :=
  if h : a ∈ Ioo (1:ℝ) 2 then
    ENNReal.ofReal (Tail.stableConst (Stable.finiteConstant ⟨a,h⟩).toReal a j)
  else ENNReal.ofReal (Tail.gaussConst j)

theorem noise_finite (a j : ℝ) : noiseConstant a j ≠ ∞ := by
  unfold noiseConstant
  split <;> exact ENNReal.ofReal_ne_top

theorem terminal_moment (hj : 1 ≤ j) (hj' : j < a)
    {H : ℝ≥0 → Ω → ℝ → Conv.Space} (hp : Tail.Pred F H)
    (l : L.Integral Conv.basis δ H N) :
    (∫⁻ ω, ‖N δ ω‖ₑ ^ j ∂P) ≤ noiseConstant a j *
      ∫⁻ ω, Tail.clock a 0 δ H ω ^ (j/a) ∂P := by
  have hj0 := zero_le_one.trans hj
  cases L with
  | white W =>
    obtain ⟨_,_,l⟩ := l
    have h := l.gaussian_maximal_clock (G:=univ) MeasurableSet.univ hj
    rw [Measure.restrict_univ] at h
    rw [noiseConstant,dite_eq_right (by simp)]
    refine le_trans ?_ h
    apply lintegral_mono_ae
    filter_upwards [terminal_le δ l.zero] with ω hw using ENNReal.rpow_le_rpow hw hj0
  | @marked α L' =>
    change Tail.Jump Conv.basis L' H 0 δ univ N at l
    have h := l.moment hp MeasurableSet.univ (G:=univ) MeasurableSet.univ hj hj'
    rw [Measure.restrict_univ] at h
    rw [noiseConstant,dite_eq_left α.property]
    refine le_trans ?_ h
    apply lintegral_mono_ae
    filter_upwards [terminal_le δ l.zero] with ω hw using ENNReal.rpow_le_rpow hw hj0

theorem weighted_noise_moment (had : RootAux.Admissible a γ)
    (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hA : Restrict.Cut δ (w D x) A)
    (hb : Paths.PredictableField F.predictable b)
    (l : L.Integral Conv.basis δ (weighted A δ a b M) N) :
    (∫⁻ ω, ‖N δ ω‖ₑ ^ (a*γ) ∂P) ≤ noiseConstant a (a*γ) *
      (radius^(a*γ) * (∫⁻ ω, budget δ a D x b M ω ∂P)^γ) := by
  have ha := zero_lt_one.trans had.lower
  have hj := mul_pos ha had.pos
  have hj1 : 1 ≤ a*γ := by rw [mul_comm]; exact had.low
  refine (terminal_moment hj1 (mul_lt_of_lt_one_right ha had.sub) (weighted_pred A hb) l).trans ?_
  apply mul_le_mul_right
  rw [mul_div_cancel_left₀ _ ha.ne']
  refine le_trans ?_ (mul_le_mul_right (RootAux.prob_power had.pos had.sub.le (budget_meas hb)) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hj.le radius_finite)]
  apply lintegral_mono
  intro ω
  refine (ENNReal.rpow_le_rpow (weighted_clock ha hδ hD hA hb ω) had.pos.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ had.pos.le,← ENNReal.rpow_mul]

def squareConstant (a j : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)^j * (radius^j * (1 + noiseConstant a j))

theorem square_finite (hj : 0 ≤ j) (a : ℝ) : squareConstant a j ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hj (by norm_num))
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hj radius_finite)
      (ENNReal.add_ne_top.mpr ⟨by norm_num,noise_finite _ _⟩))

private theorem sum_estimate (j a y z : ℝ≥0∞) :
    j * y + a * (j * z) ≤ j * (1+a) * (y+z) := by
  rw [mul_add (j * (1+a))]
  apply add_le_add
  · exact mul_le_mul_left (le_mul_of_one_le_right' le_self_add) _
  · rw [← mul_assoc,mul_comm a j]
    exact mul_le_mul_left (mul_le_mul_right le_add_self _) _

theorem path_range (h : SchemePath L c γ μ X u) : RootAux.Admissible a γ := by
  cases L with
  | white W =>
    change WhitePath W c γ μ X u at h
    exact ⟨by norm_num,le_rfl,h.range.1,h.range.2⟩
  | @marked α R =>
    change MarkedPath R c γ μ X u at h
    exact ⟨α.property.1,α.property.2.le,h.range.1,h.range.2⟩

theorem stopped_square (h : SchemePath L c γ μ X u) (hδ : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (x : ℝ) :
    StoppedSquareMoment P δ a γ D x c μ u (squareConstant a (a*γ)) := by
  have had := path_range h
  have ha := zero_lt_one.trans had.lower
  have hj := (mul_pos ha had.pos).le
  let b := amplitude c γ u
  obtain ⟨hu,hf,J,j,hr⟩ := ClockRoot.original h.original_equation05 δ
  have hb := amplitude_pred c γ hu
  obtain ⟨A,hA⟩ := Restrict.make_cut δ (w D x) (w_meas D x) (bounded_strip hD x le_rfl)
  have hstart := weighted_start hδ hD hA μ
  intro n
  let M : ℝ≥0∞ := n+1
  have hm : M ≠ ∞ := by unfold M; finiteness
  have hk : ∀ᵐ ω ∂P, Tail.clock a 0 δ (weighted A δ a b M) ω ≠ ∞ := by
    filter_upwards with ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le radius_finite)
      (ne_top_of_le_ne_top hm (budget_le ha.le hD x b M ω))) (weighted_clock ha hδ hD hA hb ω)
  obtain ⟨N,l⟩ := realize L (weighted_pred A hb) hk
  have he := weighted_norm hr (weighted_agreement hD hA hb hf hk j l μ)
  have hn := weighted_noise_moment had hδ hD hA hb l
  let m₀ := ENNReal.ofReal (evolve μ D x)
  refine le_trans (b:=∫⁻ ω, (2:ℝ≥0∞)^(a*γ) *
      ((radius * m₀)^(a*γ) + ‖N δ ω‖ₑ^(a*γ)) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [he] with ω hw
    rw [show a*γ/2 = (1/2:ℝ)*(a*γ) by ring,ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow (hw.trans (add_le_add hstart le_rfl)) hj).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hj)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hj (by norm_num)),
    lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    ENNReal.mul_rpow_of_nonneg _ _ hj,squareConstant,mul_assoc ((2:ℝ≥0∞)^(a*γ))]
  exact mul_le_mul_right ((add_le_add le_rfl hn).trans (sum_estimate _ _ _ _)) _

/-- V8 short-regularized-clock-proof, both original drivers.  The cap, the
    L² multiplier and the stopped stochastic integral are internal. -/
theorem short_regularized_clock (h : SchemePath L c γ μ X u)
    (_hδ : 0 < δ) (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128) (x : ℝ) :
    rate a γ (squareConstant a (a*γ)) ≠ ∞ ∧
    energy P δ a γ D x c u ≤ (δ:ℝ≥0∞)^θ (a*γ) *
      rate a γ (squareConstant a (a*γ)) * (1 + (ENNReal.ofReal (evolve μ D x))^(a*γ)) :=
  from_stopped_square h hδ hD hD'
    (square_finite (mul_nonneg (zero_le_one.trans (path_range h).lower.le)
      (path_range h).pos.le) a) (stopped_square h hδ hD x)

/-- A real-valued constant, fixed independently of the probability space,
    initial measure, regularization, strip, and heat pole. -/
def paperConstant (a γ : ℝ) :=
  (rate a γ (squareConstant a (a*γ))).toReal

theorem short_regularized_clock_paper {ξ : ℝ} {S : Set ℝ}
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (h : SchemePath L (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128) (x : ℝ) :
    (∫⁻ ω, ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (|heatKernel (D-p.1) (x-p.2) *
        S.indicator (fun z => ((u p.1.toNNReal ω z : ℝ)+ξ)^γ - ξ^γ) p.2| ^ a)
        ∂Clock.spaceTime δ ∂P) ≤
      ENNReal.ofReal (paperConstant a γ * (δ:ℝ)^(1-a*γ/2) *
        (1 + (∫ y, heatKernel D (x-y) ∂μ.toMeasure)^(a*γ))) := by
  classical
  have had := path_range h
  have hj := mul_pos (zero_lt_one.trans had.lower) had.pos
  have hθ : 0 ≤ 1-a*γ/2 := by
    have hu : a*γ ≤ 2 := by rw [mul_comm]; exact had.high
    linarith
  obtain ⟨hk,hc⟩ := short_regularized_clock h hδ hδ' hD hD' x
  refine le_trans ?_ (hc.trans_eq ?_)
  · apply lintegral_mono
    intro ω
    apply lintegral_mono
    intro p
    have hn : 0 ≤ ((u p.1.toNNReal ω p.2 : ℝ)+ξ)^γ - ξ^γ :=
      sub_nonneg.mpr (Real.rpow_le_rpow hξ.le
        (le_add_of_nonneg_left (NNReal.coe_nonneg _)) had.pos.le)
    by_cases hp : p.2 ∈ S
    · simp only [indicator_of_mem hp,w,amplitude,hp,ite_true,Real.coe_toNNReal _ hn,le_refl]
    · simp only [indicator_of_notMem hp,w,amplitude,hp,ite_false,NNReal.coe_zero,le_refl]
  · have hm := HeatStart.nonneg μ D x
    change _ = ENNReal.ofReal (paperConstant a γ * (δ:ℝ)^(1-a*γ/2) *
      (1 + (evolve μ D x)^(a*γ)))
    rw [paperConstant,ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (show 0 ≤ (δ:ℝ) from δ.val_nonneg) (1-a*γ/2))),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hk,← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (δ:ℝ) from δ.val_nonneg) hθ,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hm _),
      ENNReal.ofReal_one, ← ENNReal.ofReal_rpow_of_nonneg hm hj.le,θ,mul_comm ((δ:ℝ≥0∞)^(1-a*γ/2))]

#check @short_regularized_clock_paper
#print axioms short_regularized_clock_paper

#check @weighted_atom
#print axioms weighted_atom
#check @weighted_start
#print axioms weighted_start
#check @weighted_pred
#print axioms weighted_pred
#check @weighted_match
#print axioms weighted_match
#check @weighted_clock
#print axioms weighted_clock
#check @weighted_agreement
#print axioms weighted_agreement
#check @weighted_norm
#print axioms weighted_norm
#check @terminal_moment
#print axioms terminal_moment
#check @weighted_noise_moment
#print axioms weighted_noise_moment
#check @stopped_square
#print axioms stopped_square
#check @short_regularized_clock
#print axioms short_regularized_clock

end Unified.Local16.ShortInput05
