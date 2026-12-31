import Unified.RenewEquation
import Unified.MildGaussianBase

/-! Bounded deterministic tests for an evolution with a random initial measure.
The stopped-integral estimates adapt Unified.MildGaussianBase to a predictable
density with a finite clock. Only the weak increment identity uses dynamics. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Clock Unified.Mild
open Unified.Gaussian.Solution (baseStop goodOne stopProduct)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {f g : Test} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}

structure WhiteInput (W : WhiteNoise P F) (γ : ℝ) (u : Paths.Field Ω) : Prop where
  predictable : Paths.PredictableField F.predictable u
  nonneg : 0 ≤ γ
  clock : ∀ t, ∀ᵐ ω ∂P, (∫⁻ p, power u (2*γ) ω p ∂spaceTime t) < ∞

namespace WhiteInput
variable (h : WhiteInput W γ u)

include h in
omit [F.IsRightContinuous] [F.IsComplete P] in
theorem testLocal (hf : Good f) : LocallySquareIntegrable P (integrand γ u f) := by
  obtain ⟨B,hB⟩ := hf.2
  have hγ : 0 ≤ γ := h.nonneg
  intro t
  filter_upwards [h.clock t] with ω hw
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B^2)) hw
  rw [spaceTime, lintegral_prod _ (measurable_power h.predictable _ ω).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfin
  refine (lt_of_le_of_lt (lintegral_mono ?_) hfin).ne
  intro s
  dsimp only [spatialEnergy]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp only [integrand,power,Real.eNorm_eq_ofReal_abs,abs_pow,abs_mul,mul_pow,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hB (s.toNNReal,y)) 2))
  rw [← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by positivity),ENNReal.ofReal_coe_nnreal]

include h in
omit [F.IsComplete P] in
theorem stopTime (k : ℕ) : IsStoppingTime F (baseStop γ u k) :=
  (predictable_integrand h.predictable γ goodOne.1).isStoppingTime_energyStop k

include h in
omit [F.IsComplete P] in
theorem stopCover : ∀ᵐ ω ∂P, Tendsto (fun k => baseStop γ u k ω) atTop (𝓝 ⊤) :=
  ((h.testLocal goodOne).isLocalizingSequence
    (predictable_integrand h.predictable γ goodOne.1)).tendsto_top

include h in
omit [F.IsComplete P] in
theorem stopMem (hf : Good f) (k : ℕ) :
    MemLp (zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)))
      2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2
  have h1 := (predictable_integrand h.predictable γ goodOne.1).memLp_energyStop (P:=P) k
  apply (h1.norm.const_mul B).mono'
    (((predictable_integrand h.predictable γ hf.1).stopField
      (h.stopTime k)).measurable_zeroExtend.aestronglyMeasurable)
  filter_upwards with p
  change ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)) p‖ ≤
    B * ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u 1)) p‖
  simp only [zeroExtendField,stopField,integrand,Pi.one_apply,one_mul]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

omit [F.IsComplete P] in
def part (hf : Good f) (k : ℕ) (T : ℝ≥0) : Lp ℝ 2 P :=
  integralUpTo W ((predictable_integrand h.predictable γ hf.1).stopField
    (h.stopTime k)) (h.stopMem hf k) T

theorem part_agrees (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop γ u k ω →
      localIntegral W (predictable_integrand h.predictable γ hf.1) (h.testLocal hf) T ω =
        h.part hf k T ω :=
  localIntegral_agrees_stop W _ _ (h.stopTime k) (h.stopMem hf k) T

omit [F.IsComplete P] in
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
  simp only [Pi.add_apply, stopProduct γ u (f + g), stopProduct γ u f, stopProduct γ u g, add_mul]

omit [F.IsComplete P] in
theorem part_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hb : Good (block s t φ)) (hp : Good (fun z => φ z.2)) (k : ℕ) :
    h.part hb k T = h.part hp k t - h.part hp k s := by
  unfold part
  rw [integralUpTo_sub _ _ _ hs]
  unfold integralUpTo
  congr 1
  funext r ω x
  simp only [timeWindow,stopField,integrand,block,indicator,mem_Ioc]
  have : 0 ≤ s := bot_le
  split_ifs <;> simp; grind

omit [F.IsComplete P] in
theorem part_tendsto {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Good (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n => h.part (hf n) k T) atTop (𝓝 (h.part hg k T)) := by
  let ν := volume.prod (P.prod (volume : Measure ℝ)) (α := ℝ)
  let v (q : Test) := zeroExtendField (timeWindow 0 T
    (stopField (baseStop γ u k) (integrand γ u q)))
  have hv {q : Test} (hq : Good q) : MemLp (v q) 2 ν := timeWindow_memLp (h.stopMem hq k) 0 T
  have hlim : Tendsto (fun n => ∫ p, (v (f n) p - v g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B)^2 * v 1 x ^ 2)
      (fun n => ((hv (hf n)).sub (hv hg)).integrable_sq.1)
      ((hv goodOne).integrable_sq.const_mul _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · dsimp only [v]
      rw [stopProduct, stopProduct γ u g, ← sub_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      rw [← Real.norm_eq_abs]
      have hbg : ‖g (p.1.toNNReal,p.2.2)‖ ≤ B :=
        le_of_tendsto (hl _).norm (Eventually.of_forall fun n => hb n _)
      exact (norm_sub_le _ _).trans ((add_le_add (hb n _) hbg).trans (by linarith [le_abs_self (2*B)]))
    · dsimp only [v]
      simp only [stopProduct γ u (f _),stopProduct γ u g,← sub_mul,mul_pow]
      simpa using (((hl (p.1.toNNReal,p.2.2)).sub
        (tendsto_const_nhds (x := g (p.1.toNNReal,p.2.2)))).pow 2).mul_const (v 1 p ^ 2)
  suffices Tendsto (fun n => (hv (hf n)).toLp _) atTop (𝓝 ((hv hg).toLp _)) from
    ((closureIntegral W).continuous.tendsto _).comp
      (tendsto_subtype_rng.mpr this :
        Tendsto (fun n => (⟨_,(((predictable_integrand h.predictable γ (hf n).1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv (hf n))⟩ :
          (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,
            (((predictable_integrand h.predictable γ hg.1).stopField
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
omit [F.IsComplete P] in
theorem stop_tail (T : ℝ≥0) :
    Tendsto (fun k => P {ω | baseStop γ u k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let A := fun k => {ω | baseStop γ u k ω < (T : WithTop ℝ≥0)}
  have hm : Antitone A := fun _ _ hkj ω hω =>
    (energyStop_mono (integrand γ u 1) hkj ω).trans_lt hω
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
    (predictable_integrand h.predictable γ hf.1) (h.testLocal hf) T ω else 0

theorem noise_part (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop γ u k ω →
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
  rcases lt_or_ge (baseStop γ u k ω) (T : WithTop ℝ≥0) with ht|ht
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

theorem WhiteEvolution.operator (h : WhiteEvolution W γ ξ X u)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u (2*γ) ω p ∂Clock.spaceTime T) < ∞)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ ∀ f, Good f →
      ∃ (hH : PredictableField F (integrand γ u f))
        (hL : LocallySquareIntegrable P (integrand γ u f)),
        J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hH hL T ω := by
  have w : WhiteInput W γ u := ⟨h.paths.predictable,le_trans (by norm_num) h.admissible.1,
    fun t => hc.mono fun _ hw => hw t⟩
  refine ⟨w.noise T, ⟨w.noise_zero T,fun hf hg => w.noise_add hf hg T,
    fun hf hb hg hl => w.noise_limit hf hb hg hl T,?_⟩,?_⟩
  · intro s t hs ht φ hf
    obtain ⟨hL,he⟩ := h.equation φ hf
    obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    have hp : Good (fun z => φ z.2) :=
      ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
    filter_upwards [he,w.noise_block hs ht hf] with ω hw hn
    obtain ⟨_,_,ha,ea⟩ := hw.2 s
    obtain ⟨_,_,hb,eb⟩ := hw.2 t
    have hsub := hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (s : ℝ) from s.val_nonneg))
    refine ⟨hsub, ?_⟩
    have hu : Ioc (0:ℝ) s ∪ Ioc (s:ℝ) t = Ioc 0 (t:ℝ) := Ioc_union_Ioc_eq_Ioc s.val_nonneg (NNReal.coe_le_coe.mpr hs)
    have hi := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc ha hsub
    rw [hu] at hi
    rw [eb, ea, hi, hn, Pi.sub_apply]
    simp only [WhiteInput.noise,dite_eq_left hp]
    ring
  · intro f hf
    refine ⟨predictable_integrand h.paths.predictable γ hf.1,w.testLocal hf,ae_of_all _ fun ω => ?_⟩
    simp only [WhiteInput.noise,dite_eq_left hf]

end Unified.Shift
#print axioms Unified.Shift.WhiteInput.noise_limit
#print axioms Unified.Shift.WhiteEvolution.operator
