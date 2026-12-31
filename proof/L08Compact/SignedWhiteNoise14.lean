import L08Compact.SignedStableLinear14
import Unified.Local16.UniformClockRootPaths
import Unified.TailWindow
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : ℝ≥0 → Ω → ℝ → ℝ} {f g : Test}

/-- The Gaussian localization now uses the arbitrary signed coefficient,
not a power of an assumed nonnegative solution. -/
structure WhiteInput (W : WhiteNoise P F) (a : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  pred : PredictableField F a
  locally : LocallySquareIntegrable P a

theorem white_window (W : WhiteNoise P F) (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 a ω ≠ ∞) :
    WhiteInput W (Tail.window 0 1 a) := by
  refine ⟨PredictableField.timeWindow (show PredictableField F a from p) 0 1,scalar_window_local ?_⟩
  simpa only [Tail.clock_two,Tail.windowEnergy] using hf

variable (h : WhiteInput W a)
namespace WhiteInput
open Unified.Gaussian.Solution (goodOne)

include h in
theorem testPred (hf : Good f) : PredictableField F (testedCoeff a f) :=
  tested_pred h.pred hf.1

include h in
theorem testLocal (hf : Good f) : LocallySquareIntegrable P (testedCoeff a f) := by
  obtain ⟨B,hB⟩ := hf.2
  intro t
  filter_upwards [h.locally t] with ω hw
  rw [← scalar_energy] at hw ⊢
  have hfin := ENNReal.pow_ne_top (n:=2) (ENNReal.ofReal_ne_top (r:=B))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin hw) ?_
  unfold energy
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro y
  simp only [testedCoeff,eNorm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le ?_ 2) zero_le
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB _)

include h in
theorem stopTime (k : ℕ) : IsStoppingTime F (energyStop a k) :=
  h.pred.isStoppingTime_energyStop k

include h in
theorem stopCover : ∀ᵐ ω ∂P, Tendsto (fun k => energyStop a k ω) atTop (𝓝 ⊤) :=
  (h.locally.isLocalizingSequence h.pred).tendsto_top

omit m in
theorem stopProduct (a : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) (k : ℕ) (T : ℝ≥0) (p : ℝ × Ω × ℝ) :
    zeroExtendField (timeWindow 0 T (stopField (energyStop a k) (testedCoeff a f))) p =
      f (p.1.toNNReal,p.2.2) * zeroExtendField
        (timeWindow 0 T (stopField (energyStop a k) (testedCoeff a 1))) p := by
  simp only [zeroExtendField,timeWindow,stopField,testedCoeff,Pi.one_apply,one_mul]
  split_ifs <;> simp

include h in
theorem stopMem (hf : Good f) (k : ℕ) :
    MemLp (zeroExtendField (stopField (energyStop a k) (testedCoeff a f)))
      2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2
  have h1 := h.pred.memLp_energyStop (P:=P) k
  apply (h1.norm.const_mul B).mono'
    (((h.testPred hf).stopField (h.stopTime k)).measurable_zeroExtend.aestronglyMeasurable)
  filter_upwards with p
  change ‖zeroExtendField (stopField (energyStop a k) (testedCoeff a f)) p‖ ≤
    B * ‖zeroExtendField (stopField (energyStop a k) a) p‖
  simp only [zeroExtendField,stopField,testedCoeff]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

def part (hf : Good f) (k : ℕ) (T : ℝ≥0) : Lp ℝ 2 P :=
  integralUpTo W ((h.testPred hf).stopField
    (h.stopTime k)) (h.stopMem hf k) T

theorem part_agrees (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ energyStop a k ω →
      localIntegral W (h.testPred hf) (h.testLocal hf) T ω =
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
  simp only [Pi.add_apply, stopProduct a (f + g), stopProduct a f, stopProduct a g, add_mul]

theorem part_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hb : Good (block s t φ)) (hp : Good (fun z => φ z.2)) (k : ℕ) :
    h.part hb k T = h.part hp k t - h.part hp k s := by
  unfold part
  rw [integralUpTo_sub _ _ _ hs]
  unfold integralUpTo
  congr 1
  funext r ω x
  simp only [timeWindow,stopField,testedCoeff,block,indicator,mem_Ioc]
  have : 0 ≤ s := bot_le
  split_ifs <;> simp; grind

theorem part_tendsto {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Good (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n => h.part (hf n) k T) atTop (𝓝 (h.part hg k T)) := by
  let ν := volume.prod (P.prod (volume : Measure ℝ)) (α := ℝ)
  let v (q : Test) := zeroExtendField (timeWindow 0 T
    (stopField (energyStop a k) (testedCoeff a q)))
  have hv {q : Test} (hq : Good q) : MemLp (v q) 2 ν := timeWindow_memLp (h.stopMem hq k) 0 T
  have hlim : Tendsto (fun n => ∫ p, (v (f n) p - v g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B)^2 * v 1 x ^ 2)
      (fun n => ((hv (hf n)).sub (hv hg)).integrable_sq.1)
      ((hv goodOne).integrable_sq.const_mul _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · dsimp only [v]
      rw [stopProduct a, stopProduct a g, ← sub_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      rw [← Real.norm_eq_abs]
      have hbg : ‖g (p.1.toNNReal,p.2.2)‖ ≤ B :=
        le_of_tendsto (hl _).norm (Eventually.of_forall fun n => hb n _)
      exact (norm_sub_le _ _).trans ((add_le_add (hb n _) hbg).trans (by linarith [le_abs_self (2*B)]))
    · dsimp only [v]
      simp only [stopProduct a (f _),stopProduct a g,← sub_mul,mul_pow]
      simpa using (((hl (p.1.toNNReal,p.2.2)).sub
        (tendsto_const_nhds (x := g (p.1.toNNReal,p.2.2)))).pow 2).mul_const (v 1 p ^ 2)
  suffices Tendsto (fun n => (hv (hf n)).toLp _) atTop (𝓝 ((hv hg).toLp _)) from
    ((closureIntegral W).continuous.tendsto _).comp
      (tendsto_subtype_rng.mpr this :
        Tendsto (fun n => (⟨_,(((h.testPred (hf n)).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv (hf n))⟩ :
          (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,
            (((h.testPred hg).stopField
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
    Tendsto (fun k => P {ω | energyStop a k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let A := fun k => {ω | energyStop a k ω < (T : WithTop ℝ≥0)}
  have hm : Antitone A := fun _ _ hkj ω hω =>
    (energyStop_mono a hkj ω).trans_lt hω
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
    (h.testPred hf) (h.testLocal hf) T ω else 0

theorem noise_initial (hf : Good f) : h.noise 0 f = 0 := by
  funext ω
  simp [noise,hf,(localIntegral_spec W (h.testPred hf)
    (h.testLocal hf)).2.1]

theorem noise_continuous (hf : Good f) (ω : Ω) : Continuous (fun t => h.noise t f ω) := by
  simp only [noise,dite_eq_left hf]
  exact continuous_const.mul ((localIntegral_spec W _ (h.testLocal hf)).1.1 ω)

theorem noise_adapted (hf : Good f) (t : ℝ≥0) : Measurable[F t] (h.noise t f) := by
  unfold noise
  simp only [dite_eq_left hf]
  exact measurable_const.mul (((localIntegral_spec W (h.testPred hf)
    (h.testLocal hf)).2.2.1 t).measurable)

theorem noise_part (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ energyStop a k ω →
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
  rcases lt_or_ge (energyStop a k ω) (T : WithTop ℝ≥0) with ht|ht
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


end WhiteInput
end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.WhiteInput.noise_limit
#print axioms DotCMCompact.SignedMild.WhiteInput.noise_block
