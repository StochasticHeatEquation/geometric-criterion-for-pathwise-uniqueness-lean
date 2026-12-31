import Unified.DotTakeover.SourceTerminal

/-! Deterministic bounded tests against arbitrary signed predictable
coefficients. The common-stop Walsh proof specializes the argument of
Unified.MildGaussianBase. The jump proof uses Unified.TailStable and
Unified.MildStableRisk on the given marked PRM. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology Unified
open Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.Group11.Source

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {H : ℝ≥0 → Ω → ℝ → ℝ} {f g : Test} {T : ℝ≥0}

def weighted (H : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  f (s,y) * H s ω y

theorem pred_weight (hp : PredictableField F H) (hf : Measurable f) :
    PredictableField F (weighted H f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) := hp
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  exact (hf.comp (ht.prodMk measurable_snd)).mul h

structure WhiteData (W : WhiteNoise P F) (H : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  pred : PredictableField F H
  loc : LocallySquareIntegrable P H

namespace WhiteData
variable (h : WhiteData W H)

include h in
theorem testLocal (hf : Good f) : LocallySquareIntegrable P (weighted H f) := by
  obtain ⟨B,hB⟩ := hf.2
  intro t
  filter_upwards [h.loc t] with ω hw
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=B^2)) hw
  unfold pathEnergy at hfin
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfin
  refine ne_top_of_le_ne_top hfin (lintegral_mono ?_)
  intro s
  dsimp only [spatialEnergy]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp only [weighted,Real.eNorm_eq_ofReal_abs,abs_pow,abs_mul,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hB (s.toNNReal,y)) 2)) le_rfl

def baseStop (H : ℝ≥0 → Ω → ℝ → ℝ) (k : ℕ) := energyStop (weighted H 1) k
theorem goodOne : Good 1 := ⟨measurable_const,1,fun _ => by simp⟩

include h in
theorem stopTime (k : ℕ) : IsStoppingTime F (baseStop H k) :=
  (pred_weight h.pred goodOne.1).isStoppingTime_energyStop k

include h in
theorem stopCover : ∀ᵐ ω ∂P, Tendsto (fun k => baseStop H k ω) atTop (𝓝 ⊤) :=
  ((h.testLocal goodOne).isLocalizingSequence
    (pred_weight h.pred goodOne.1)).tendsto_top

omit m in
theorem stopProduct (H : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) (k : ℕ) (T : ℝ≥0) (p : ℝ × Ω × ℝ) :
    zeroExtendField (timeWindow 0 T (stopField (baseStop H k) (weighted H f))) p =
      f (p.1.toNNReal,p.2.2) * zeroExtendField
        (timeWindow 0 T (stopField (baseStop H k) (weighted H 1))) p := by
  simp only [zeroExtendField,timeWindow,stopField,weighted,Pi.one_apply,one_mul]
  split_ifs <;> simp

include h in
theorem stopMem (hf : Good f) (k : ℕ) :
    MemLp (zeroExtendField (stopField (baseStop H k) (weighted H f)))
      2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2
  have h1 := (pred_weight h.pred goodOne.1).memLp_energyStop (P:=P) k
  apply (h1.norm.const_mul B).mono'
    (((pred_weight h.pred hf.1).stopField
      (h.stopTime k)).measurable_zeroExtend.aestronglyMeasurable)
  filter_upwards with p
  change ‖zeroExtendField (stopField (baseStop H k) (weighted H f)) p‖ ≤
    B * ‖zeroExtendField (stopField (baseStop H k) (weighted H 1)) p‖
  simp only [zeroExtendField,stopField,weighted,Pi.one_apply,one_mul]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

def part (hf : Good f) (k : ℕ) (T : ℝ≥0) : Lp ℝ 2 P :=
  integralUpTo W ((pred_weight h.pred hf.1).stopField
    (h.stopTime k)) (h.stopMem hf k) T

theorem part_agrees (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop H k ω →
      localIntegral W (pred_weight h.pred hf.1) (h.testLocal hf) T ω =
        h.part hf k T ω :=
  localIntegral_agrees_stop W _ _ (h.stopTime k) (h.stopMem hf k) T

theorem part_add (hf : Good f) (hg : Good g) (hs : Good (f + g)) (k : ℕ) (T : ℝ≥0) :
    h.part hs k T = h.part hf k T + h.part hg k T := by
  unfold part integralUpTo predictableIntegral
  rw [← map_add]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (h.stopMem hs k) 0 T).toLp _ =
    (timeWindow_memLp (h.stopMem hf k) 0 T).toLp _ + (timeWindow_memLp (h.stopMem hg k) 0 T).toLp _
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [Pi.add_apply, stopProduct H (f + g), stopProduct H f, stopProduct H g, add_mul]

theorem part_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hb : Good (block s t φ)) (hp : Good (fun z => φ z.2)) (k : ℕ) :
    h.part hb k T = h.part hp k t - h.part hp k s := by
  unfold part
  rw [integralUpTo_sub _ _ _ hs]
  unfold integralUpTo
  congr 1
  funext r ω x
  simp only [timeWindow,stopField,weighted,block,indicator,mem_Ioc]
  have : 0 ≤ s := bot_le
  split_ifs <;> simp; grind

theorem part_tendsto {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Good (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n => h.part (hf n) k T) atTop (𝓝 (h.part hg k T)) := by
  let ν := volume.prod (P.prod (volume : Measure ℝ)) (α := ℝ)
  let v (q : Test) := zeroExtendField (timeWindow 0 T
    (stopField (baseStop H k) (weighted H q)))
  have hv {q : Test} (hq : Good q) : MemLp (v q) 2 ν := timeWindow_memLp (h.stopMem hq k) 0 T
  have hlim : Tendsto (fun n => ∫ p, (v (f n) p - v g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B)^2 * v 1 x ^ 2)
      (fun n => ((hv (hf n)).sub (hv hg)).integrable_sq.1)
      ((hv goodOne).integrable_sq.const_mul _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · dsimp only [v]
      rw [stopProduct, stopProduct H g, ← sub_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      rw [← Real.norm_eq_abs]
      have hbg : ‖g (p.1.toNNReal,p.2.2)‖ ≤ B :=
        le_of_tendsto (hl _).norm (Eventually.of_forall fun n => hb n _)
      exact (norm_sub_le _ _).trans ((add_le_add (hb n _) hbg).trans (by linarith [le_abs_self (2*B)]))
    · dsimp only [v]
      simp only [stopProduct H (f _),stopProduct H g,← sub_mul,mul_pow]
      simpa using (((hl (p.1.toNNReal,p.2.2)).sub
        (tendsto_const_nhds (x := g (p.1.toNNReal,p.2.2)))).pow 2).mul_const (v 1 p ^ 2)
  suffices Tendsto (fun n => (hv (hf n)).toLp _) atTop (𝓝 ((hv hg).toLp _)) from
    ((closureIntegral W).continuous.tendsto _).comp
      (tendsto_subtype_rng.mpr this :
        Tendsto (fun n => (⟨_,(((pred_weight h.pred (hf n).1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv (hf n))⟩ :
          (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,
            (((pred_weight h.pred hg.1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv hg)⟩))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [Real.sqrt_zero] at hx
  apply hx.congr
  intro n
  have he : ‖(hv (hf n)).toLp _ - (hv hg).toLp _‖ ^ 2 = ∫ p, (v (f n) p - v g p)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hv (hf n)).sub (hv hg)).coeFn_toLp] with p hp
    simp [hp,sq]
  change Real.sqrt (∫ p, (v (f n) p - v g p)^2 ∂ν) = _
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

include h in
theorem stop_tail (T : ℝ≥0) :
    Tendsto (fun k => P {ω | baseStop H k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let A := fun k => {ω | baseStop H k ω < (T : WithTop ℝ≥0)}
  have hm : Antitone A := fun _ _ hkj ω hω =>
    (energyStop_mono (weighted H 1) hkj ω).trans_lt hω
  have hs (k) : MeasurableSet (A k) := F.le T _ ((h.stopTime k).measurableSet_lt T)
  have he : P (⋂ k, A k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.stopCover] with ω hw
    obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
    exact fun hx => hk.not_ge (le_of_lt (mem_iInter.mp hx k))
  have hl := tendsto_measure_iInter_atTop (μ := P) (fun k => (hs k).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he] at hl
  exact hl

open Classical in
def noise (T : ℝ≥0) (f : Test) (ω : Ω) :=
  if hf : Good f then Real.sqrt 2 * localIntegral W
    (pred_weight h.pred hf.1) (h.testLocal hf) T ω else 0

theorem noise_initial (hf : Good f) : h.noise 0 f = 0 := by
  funext ω
  simp [noise,hf,(localIntegral_spec W (pred_weight h.pred hf.1)
    (h.testLocal hf)).2.1]

theorem noise_continuous (hf : Good f) (ω : Ω) : Continuous (fun t => h.noise t f ω) := by
  simp only [noise,dite_eq_left hf]
  exact continuous_const.mul ((localIntegral_spec W _ (h.testLocal hf)).1.1 ω)

theorem noise_adapted (hf : Good f) (t : ℝ≥0) : Measurable[F t] (h.noise t f) := by
  unfold noise
  simp only [dite_eq_left hf]
  exact measurable_const.mul (((localIntegral_spec W (pred_weight h.pred hf.1)
    (h.testLocal hf)).2.2.1 t).measurable)

theorem noise_part (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop H k ω →
      h.noise T f ω = Real.sqrt 2 * h.part hf k T ω := by
  filter_upwards [h.part_agrees hf k T] with ω hw ht
  simp only [noise,dite_eq_left hf,hw ht]

theorem noise_add (hf : Good f) (hg : Good g) (T : ℝ≥0) :
    h.noise T (f + g) =ᵐ[P] h.noise T f + h.noise T g := by
  filter_upwards [h.stopCover, ae_all_iff.mpr fun k => h.noise_part hf k T,
    ae_all_iff.mpr fun k => h.noise_part hg k T,
    ae_all_iff.mpr fun k => h.noise_part (hf.add hg) k T,
    ae_all_iff.mpr fun k => Lp.coeFn_add (h.part hf k T) (h.part hg k T)]
    with ω hw h1 h2 h3 h4
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  rw [Pi.add_apply, h1 k hk.le,h2 k hk.le,h3 k hk.le, h.part_add hf hg _ k T,h4 k,Pi.add_apply,
    mul_add]

theorem noise_zero (T : ℝ≥0) : h.noise T 0 =ᵐ[P] 0 := by
  have hz : Good 0 := ⟨measurable_const,0,fun _ => by simp⟩
  filter_upwards [h.noise_add hz hz T] with ω hw
  simp only [zero_add,Pi.add_apply] at hw
  change h.noise T 0 ω = 0
  linarith


theorem noise_limit {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Measurable (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (T : ℝ≥0) :
    TendstoInMeasure P (fun n => h.noise T (f n)) atTop (h.noise T g) := by
  have hq (n : ℕ) : Good (f n) := ⟨hf n,B,hb n⟩
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hp := ENNReal.half_pos hδ.ne'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp (h.stop_tail T) _ hp).exists
  have hc : Tendsto (fun n => Real.sqrt 2 • h.part (hq n) k T) atTop
      (𝓝 (Real.sqrt 2 • h.part hg k T)) :=
    (h.part_tendsto hq hb hg hl k T).const_smul _
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_of_tendsto_Lp hc ε hε) _ hp]
    with n hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add hk hn).trans_eq (ENNReal.add_halves δ)))
  filter_upwards [h.noise_part (hq n) k T,h.noise_part hg k T,
    Lp.coeFn_smul (Real.sqrt 2) (h.part (hq n) k T),
    Lp.coeFn_smul (Real.sqrt 2) (h.part hg k T)] with ω hx hy ex ey
  intro hw
  rcases lt_or_ge (baseStop H k ω) (T : WithTop ℝ≥0) with ht|ht
  · exact Or.inl ht
  right
  simpa only [mem_ofPred_eq, ex,ey, Pi.smul_apply,smul_eq_mul,hx ht,hy ht] using hw

theorem noise_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hφ : IsTest φ) :
    h.noise T (block s t φ) =ᵐ[P]
      h.noise t (fun z => φ z.2) - h.noise s (fun z => φ z.2) := by
  have hb := good_block s t hφ
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hp : Good (fun z => φ z.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
  filter_upwards [h.stopCover, ae_all_iff.mpr fun k => h.noise_part hb k T,
    ae_all_iff.mpr fun k => h.noise_part hp k t,
    ae_all_iff.mpr fun k => h.noise_part hp k s,
    ae_all_iff.mpr fun k => Lp.coeFn_sub (h.part hp k t) (h.part hp k s)]
    with ω hw h1 h2 h3 h4
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have hkt := (WithTop.coe_le_coe.mpr ht).trans hk.le
  have hks := (WithTop.coe_le_coe.mpr hs).trans hkt
  rw [Pi.sub_apply, h1 k hk.le,h2 k hkt,h3 k hks, h.part_block hs ht hb hp k,h4 k,
    Pi.sub_apply,mul_sub]


theorem on_tests (T : ℝ≥0) : Noise P (h.noise T) := by
  refine ⟨?_,fun hf hg => h.noise_add hf hg T,fun hm hb hg hl => h.noise_limit hm hb hg hl T⟩
  intro f hf
  exact ((h.noise_adapted hf T).mono (F.le T) le_rfl).aestronglyMeasurable

/-- Only the clock through T is required. Extend the coefficient by zero
before applying the local-integral API on the half-line. -/
theorem through (W : WhiteNoise P F) (hp : PredictableField F H)
    (hi : ∀ᵐ ω ∂P, pathEnergy H T ω ≠ ∞) : WhiteData W (timeWindow 0 T H) := by
  refine ⟨hp.timeWindow 0 T, fun t => ?_⟩
  filter_upwards [hi] with ω hw
  refine ne_top_of_le_ne_top hw ?_
  unfold pathEnergy
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases ht : s ∈ Ioc (0:ℝ) (t:ℝ)
  · rw [indicator_of_mem ht]
    have hs : 0 < s.toNNReal := Real.toNNReal_pos.mpr ht.1
    by_cases hx : s ≤ (T:ℝ)
    · have hs' := Real.toNNReal_le_iff_le_coe.mpr hx
      rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) (T:ℝ) from ⟨ht.1,hx⟩)]
      simp [spatialEnergy,timeWindow,hs,hs']
    · have hs' : ¬ s.toNNReal ≤ T := fun he => hx (Real.toNNReal_le_iff_le_coe.mp he)
      simp [spatialEnergy,timeWindow,hs',hx]
  rw [indicator_of_notMem ht]
  exact bot_le

end WhiteData

open Unified.Stable
variable {a : Index} {D : MarkedPRM a P F}

def amplitude (H : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  weighted H f s ω y

def marked (H : ℝ≥0 → Ω → ℝ → ℝ) (T : ℝ≥0) (f : Test) :=
  markedSlice (amplitude H f) 0 T univ

theorem amplitude_fin
    (hc : ∀ᵐ ω ∂P, amplitudeClock a (fun w t y => H t w y) 0 T ω < ∞) (hf : Good f) :
    ∀ᵐ ω ∂P, amplitudeClock a (amplitude H f) 0 T ω < ∞ := by
  obtain ⟨B,hB⟩ := hf.2
  have ha := zero_lt_one.trans a.property.1
  filter_upwards [hc] with ω hw
  have hx := ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg ha.le
      (ENNReal.ofReal_ne_top (r:=B)))) hw
  unfold amplitudeClock at hx
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top)] at hx
  refine lt_of_le_of_lt (lintegral_mono ?_) hx
  intro t
  dsimp only
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  change ‖f (t,x) * H t ω x‖ₑ ^ a.val ≤
    ENNReal.ofReal B ^ a.val * ‖H t ω x‖ₑ ^ a.val
  rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hB (t,x))) ha.le) le_rfl

theorem jump_tests (D : MarkedPRM a P F) (hp : PredictableField F H)
    (hc : ∀ᵐ ω ∂P, amplitudeClock a (fun w t y => H t w y) 0 T ω < ∞) :
    ∃ J, Noise P J ∧ ∀ f, Good f → ∃ I,
      Compensated D (marked H T f) I ∧ J f = I T := by
  classical
  have ex (f : Test) : ∃ I, Good f → Compensated D (marked H T f) I ∧ Adapted F I := by
    by_cases hf : Good f
    · obtain ⟨I,hi,ha,_⟩ := D.exists_slice (H:=amplitude H f) (pred_weight hp hf.1)
        MeasurableSet.univ (amplitude_fin hc hf)
      exact ⟨I,fun _ => ⟨hi,ha⟩⟩
    · exact ⟨0,fun k => (hf k).elim⟩
  choose I hi using ex
  refine ⟨fun f => I f T,⟨?_,?_,?_⟩,fun f hf => ⟨I f,(hi f hf).1,rfl⟩⟩
  · intro f hf
    exact (((hi f hf).2 T).mono (F.le T) le_rfl).aestronglyMeasurable
  · intro f g hf hg
    have add := (hi f hf).1.add (hi g hg).1
    have he : marked H T f + marked H T g = marked H T (f+g) := by
      funext z
      simp only [marked,markedSlice,amplitude,weighted,Pi.add_apply,indicator,add_mul]
      split_ifs <;> simp
    rw [he] at add
    filter_upwards [((hi _ (hf.add hg)).1.unique add)] with ω hw
    exact hw T
  · intro f g B hm hb hg hl
    have hB : Good (fun _ => B) := ⟨measurable_const,‖B‖,fun _ => le_rfl⟩
    have cost := (hi _ hB).1.localCost
    refine Compensated.dominated (fun n => (hi (f n) ⟨hm n,B,hb n⟩).1)
      (hi g hg).1 cost ?_ ?_ T
    · intro n z
      simp only [marked,markedSlice,indicator,amplitude,weighted]
      split_ifs
      · simp only [abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
      · exact le_rfl
    · intro z
      simp only [marked,markedSlice,indicator,amplitude,weighted]
      split_ifs
      · exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
      · exact tendsto_const_nhds


open scoped BoundedContinuousFunction
variable {X : Paths.Process Ω} {t : ℝ≥0} (S : Kernel Ω (ℝ≥0 × ℝ))

theorem white_terminal (h : WhiteData W H)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω))
    (w : Prefix S P X T (h.noise T))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun q => X q ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (f : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, pair (X t ω) f =
      Real.sqrt 2 * localIntegral W (pred_weight h.pred (backward_good t t f).1)
        (h.testLocal (backward_good t t f)) T ω + ∫ z, backward t t f z ∂S ω := by
  simpa only [WhiteData.noise,dite_eq_left (backward_good t t f)] using
    terminal S (h.on_tests T) fin w hc hi ht f

/-- The test inside the integral is already zero outside (0,t]. Distinct
versions in the separate weak equations need no simultaneous null set. -/
theorem jump_terminal (D : MarkedPRM a P F) (hp : PredictableField F H)
    (hclock : ∀ᵐ ω ∂P, amplitudeClock a (fun w s y => H s w y) 0 T ω < ∞)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω))
    (w : ∀ {r : ℝ≥0}, r ≤ T → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (marked H T (block 0 r φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
          pair (X r ω) φ = 1/2 * (∫ q in Ioc (0:ℝ) (r:ℝ), drift X φ ω q)
            + (I T ω + ∫ z, block 0 r φ z ∂S ω))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun q => X q ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (f : ℝ →ᵇ ℝ) :
    ∃ I, Compensated D (marked H T (backward t t f)) I ∧
      ∀ᵐ ω ∂P, pair (X t ω) f = I T ω + ∫ z, backward t t f z ∂S ω := by
  obtain ⟨J,hj,e⟩ := jump_tests D hp hclock
  have pref : Prefix S P X T J := by
    intro r hr φ hp'
    obtain ⟨I,hI,hw⟩ := w hr hp'
    obtain ⟨L,hL,he⟩ := e _ (good_block 0 r hp')
    filter_upwards [hw,hL.unique hI] with ω hv hu
    rw [forced,he,hu T]
    exact hv
  obtain ⟨I,hI,he⟩ := e _ (backward_good t t f)
  refine ⟨I,hI,?_⟩
  have hb := terminal S hj fin pref hc hi ht f
  rwa [he] at hb

end SHEUnified.Group11.Source
