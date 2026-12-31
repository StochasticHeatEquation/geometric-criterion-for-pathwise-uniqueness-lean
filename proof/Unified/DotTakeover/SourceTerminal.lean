import Mathlib.Probability.Kernel.MeasurableIntegral
import Unified.MildSpaceTime
import Unified.MildSemigroup
import Unified.HolderChainMoment
import SheTheorem.HeatKernel
import Unified.MildRestart
import Unified.MildStableRisk
import Unified.TailLayer
import Unified.TailStable
import Unified.ConvWalsh
import Unified.ConvStable
import Unified.Local16.RootMoment
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! source-backward-terminal-test-proof.  The noise below is tested only
against bounded deterministic functions. Its driver-specific construction
is separate from the source term and the backward heat argument. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Source
open Unified.Mild Unified.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T t : ℝ≥0} {X : Paths.Process Ω} {J : Test → Ω → ℝ}

/-- Analytic facts about the stochastic integral on the fixed horizon.
There is no weak equation or terminal identity in this interface. -/
structure Noise (P : Measure Ω) (J : Test → Ω → ℝ) : Prop where
  meas : ∀ {f}, Good f → AEStronglyMeasurable (J f) P
  add : ∀ {f g}, Good f → Good g → J (f+g) =ᵐ[P] J f + J g
  limit : ∀ {f : ℕ → Test} {g : Test} {B : ℝ}, (∀ n, Measurable (f n)) →
    (∀ n z, ‖f n z‖ ≤ B) → Good g →
    (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
    TendstoInMeasure P (fun n => J (f n)) atTop (J g)

variable (S : Kernel Ω (ℝ≥0 × ℝ))

def forced (J : Test → Ω → ℝ) (f : Test) (ω : Ω) :=
  J f ω + ∫ z, f z ∂S ω

def Prefix (P : Measure Ω) (X : Paths.Process Ω) (T : ℝ≥0)
    (J : Test → Ω → ℝ) : Prop :=
  ∀ {r : ℝ≥0}, r ≤ T → ∀ {f}, IsTest f →
    ∀ᵐ ω ∂P, IntegrableOn (drift X f ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
      pair (X r ω) f = 1/2 * (∫ q in Ioc (0:ℝ) (r:ℝ), drift X f ω q)
        + forced S J (block 0 r f) ω

private theorem good_int {f : Test} (h : Good f) {M : Measure (ℝ≥0 × ℝ)}
    [IsFiniteMeasure M] : Integrable f M := by
  obtain ⟨hm,C,hC⟩ := h
  exact (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ hC)

theorem forced_add (h : Noise P J) (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω))
    {f g : Test} (hf : Good f) (hg : Good g) :
    forced S J (f + g) =ᵐ[P] forced S J f + forced S J g := by
  filter_upwards [fin,h.add hf hg] with ω hω e
  letI : IsFiniteMeasure (S ω) := hω
  change J (f+g) ω + (∫ z, (f+g) z ∂S ω) =
    (J f ω + (∫ z, f z ∂S ω)) + (J g ω + (∫ z, g z ∂S ω))
  rw [e, Pi.add_apply, integral_add' (good_int hf) (good_int hg)]
  ring

theorem operator [IsProbabilityMeasure P] (h : Noise P J)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) (w : Prefix S P X T J) :
    Operator P X T (forced S J) := by
  refine ⟨?_,fun hf hg => forced_add S h fin hf hg,?_,?_⟩
  · have hz : Good 0 := ⟨measurable_const,0,fun z => by simp⟩
    have e := forced_add S h fin hz hz
    rw [zero_add] at e
    filter_upwards [e] with ω hw
    exact (add_left_cancel ((add_zero _).trans hw)).symm
  · intro f g B hm hb hg hl
    have meas (n : ℕ) : AEStronglyMeasurable (forced S J (f n)) P :=
      (h.meas ⟨hm n,B,hb n⟩).add
        ((hm n).stronglyMeasurable.integral_kernel (κ:=S)).aestronglyMeasurable
    refine (exists_seq_tendstoInMeasure_atTop_iff meas).mpr ?_
    intro σ hσ
    obtain ⟨τ,hτ,he⟩ := ((h.limit hm hb hg hl).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨τ,hτ,?_⟩
    filter_upwards [fin,he] with ω hω heω
    letI : IsFiniteMeasure (S ω) := hω
    have d : Tendsto (fun n => ∫ z, f n z ∂S ω) atTop (𝓝 (∫ z, g z ∂S ω)) :=
      tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
    exact heω.add (d.comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop))
  · intro s r hsr hr f hf
    have he : block 0 s f + block s r f = block 0 r f := by
      funext z
      by_cases hp : 0 < z.1
      · by_cases hl : z.1 ≤ s
        · simp [block,hp,hl,hl.trans hsr,not_lt.mpr hl]
        · by_cases hz : z.1 ≤ r <;> simp [block, hp, hl, lt_of_not_ge hl, hz]
      · have hn : ¬ s < z.1 := fun hs => hp ((show 0 ≤ s from bot_le).trans_lt hs)
        simp [block,hp,hn]
    have hst : (s:ℝ) ≤ r := hsr
    have hu : Ioc (0:ℝ) s ∪ Ioc (s:ℝ) r = Ioc 0 (r:ℝ) := Set.Ioc_union_Ioc_eq_Ioc s.val_nonneg hst
    have a := forced_add S h fin (good_block 0 s hf) (good_block s r hf)
    rw [he] at a
    filter_upwards [a,w (hsr.trans hr) hf,w hr hf] with ω ea es er
    have isr := er.1.mono_set (Ioc_subset_Ioc_left s.val_nonneg)
    have ei := setIntegral_union (s:=Ioc (0:ℝ) s) (t:=Ioc (s:ℝ) r)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc es.1 isr
    rw [hu] at ei
    refine ⟨isr,?_⟩
    rw [er.2,es.2,ei,ea,Pi.add_apply]
    ring

private theorem cut_bound (n : ℕ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ‖Clock.test n x * f x‖ ≤ ‖f‖ := by
  rw [norm_mul,Real.norm_of_nonneg (Clock.test_nonneg n x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) Clock.bump.le_one).trans (f.norm_coe_le_norm x)

private def cut (n : ℕ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup _ ((Clock.test_smooth n).1.continuous.mul f.continuous)
    ‖f‖ (cut_bound n f)

private theorem cut_limit (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Tendsto (fun n => cut n f x) atTop (𝓝 (f x)) := by
  obtain ⟨i,hi⟩ := exists_nat_gt |x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  change f x = Clock.test n x * f x
  rw [Clock.test_core (hi.le.trans (Nat.cast_le.mpr hn)),one_mul]

private theorem cut_back (t : ℝ≥0) (f : ℝ →ᵇ ℝ) (z : ℝ≥0 × ℝ) :
    Tendsto (fun n => backward t t (cut n f) z) atTop (𝓝 (backward t t f z)) := by
  by_cases hz : z.1 ∈ Ioc 0 t
  · simp only [backward,onTime,indicator_of_mem hz,heat]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => ((cut n f).continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => cut_bound n f _)
      (ae_of_all _ fun _ => cut_limit f _)
  · simp [backward,onTime,hz]

/-- Includes f=1. Neither the random source nor its mass needs an
expectation bound for this identity. -/
theorem terminal [IsProbabilityMeasure P] (h : Noise P J)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) (w : Prefix S P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun q => X q ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (f : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, pair (X t ω) f = J (backward t t f) ω +
      ∫ z, backward t t f z ∂S ω := by
  have op := (operator S h fin w).restrict ht
  have hf (n : ℕ) : Integrable (cut n f) := by
    apply (cut n f).continuous.integrable_of_hasCompactSupport
    change HasCompactSupport (Clock.test n * (f : ℝ → ℝ))
    exact (Clock.test_smooth n).2.mul_right
  have hb (n : ℕ) : ‖cut n f‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (cut_bound n f)
  have e : forced S J (backward t t f) =ᵐ[P] fun ω => pair (X t ω) f := by
    refine op.limit_ae (f:=fun n => backward t t (cut n f)) (B:=‖f‖)
      (fun n => (backward_good _ _ _).1)
      (fun n z => (backward_bound _ _ _ z).trans (hb n))
      (backward_good t t f) (cut_back t f) ?_
    filter_upwards [ae_all_iff.mpr (fun n => op.terminal hc hi (cut n f) (hf n))] with ω hw
    have d : Tendsto (fun n => pair (X t ω) (cut n f)) atTop (𝓝 (pair (X t ω) f)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun n => (cut n f).continuous.aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ (cut_bound n f)) (ae_of_all _ (cut_limit f))
    exact d.congr' (Eventually.of_forall fun n => by simpa [pair] using hw n)
  exact e.symm

theorem at_endpoint (t : ℝ≥0) (ht : 0 < t) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    backward t t f (t,x) = f x := by
  simp [backward,onTime,ht]

end SHEUnified.Group11.Source

namespace SHEUnified.Group11.Source
open Unified.Mild Unified.Gaussian

abbrev Z := ℝ≥0 × ℝ
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
  {T t : ℝ≥0} {X : Paths.Process Ω} {J : Test → Ω → ℝ}

/-- Time is elapsed time after the cut. The indicator excludes pre-cut
mass even in the case of a source atom at elapsed time zero. -/
def move (t : ℝ≥0) : Z → Measure ℝ :=
  (Prod.fst ⁻¹' Ioc 0 t).indicator fun z =>
    (gaussianReal 0 1).map (fun w => Real.sqrt ((t:ℝ)-z.1) * w + z.2)

lemma move_meas (t : ℝ≥0) : Measurable (move t) := by
  apply Measurable.indicator _ (measurable_fst measurableSet_Ioc)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let g := fun u : Z × ℝ => Real.sqrt ((t:ℝ)-u.1.1) * u.2 + u.1.2
  have hg : Measurable g := by unfold g; fun_prop
  have e (z : Z) : ((gaussianReal 0 1).map (fun w =>
      Real.sqrt ((t:ℝ)-z.1) * w + z.2)) A =
      gaussianReal 0 1 (Prod.mk z ⁻¹' (g ⁻¹' A)) :=
    Measure.map_apply (by fun_prop) hA
  simp_rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ:=Kernel.const Z (gaussianReal 0 1)) (hg hA)

lemma move_mass (t : ℝ≥0) (z : Z) : move t z univ ≤ 1 := by
  by_cases hz : z.1 ∈ Ioc 0 t
  · rw [move,indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc 0 t from hz),
      Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]
  · simp [move,hz]

def Pheat (h y : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if h = 0 then f y else ∫⁻ x, ENNReal.ofReal (heatKernel h (x-y)) * f x

theorem move_test (t : ℝ≥0) (z : Z) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂move t z) =
      (Prod.fst ⁻¹' Ioc 0 t).indicator
        (fun u : Z => Pheat ((t:ℝ)-u.1) u.2 f) z := by
  by_cases hz : z.1 ∈ Ioc 0 t
  · have hu : z ∈ Prod.fst ⁻¹' Ioc 0 t := hz
    rw [move,indicator_of_mem hu,indicator_of_mem hu]
    let h := (t:ℝ)-z.1
    have hh : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2)
    let v : ℝ≥0 := ⟨h,hh⟩
    have hmap : (gaussianReal 0 1).map (fun w => Real.sqrt h * w + z.2) =
        gaussianReal z.2 v := by
      rw [show (fun w => Real.sqrt h * w + z.2) = (· + z.2) ∘ (Real.sqrt h * ·) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
        gaussianReal_map_add_const,mul_zero,zero_add,mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt hh)
    change (∫⁻ x, f x ∂(gaussianReal 0 1).map (fun w => Real.sqrt h*w + z.2)) = Pheat h z.2 f
    rw [hmap,Pheat]
    rcases hh.eq_or_lt with e|hp
    · have ez : v = 0 := NNReal.eq e.symm
      rw [ite_eq_left e.symm,ez,gaussianReal_zero_var,lintegral_dirac]
    have ne : v ≠ 0 := by
      intro a
      exact hp.ne' (congrArg (fun w : ℝ≥0 => (w : ℝ)) a)
    rw [ite_eq_right hp.ne',gaussianReal_of_var_ne_zero _ ne,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF z.2 v) hf]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply,gaussianPDF]
    rw [← neg_sub z.2 x,heatKernel_neg,heatKernel_sub_eq_gaussianPDFReal hp]
  simp [move,hz]

def reward (S : Kernel Ω Z) (t : ℝ≥0) (f : ℝ → ℝ≥0∞) (ω : Ω) :=
  ∫⁻ z in Prod.fst ⁻¹' Ioc 0 t, Pheat ((t:ℝ)-z.1) z.2 f ∂S ω

lemma positive_back (t : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (z : Z) :
    0 ≤ backward t t f z ∧
    ENNReal.ofReal (backward t t f z) = ∫⁻ x, ENNReal.ofReal (f x) ∂move t z := by
  by_cases hz : z.1 ∈ Ioc 0 t
  · let g := fun w : ℝ => Real.sqrt ((t:ℝ)-z.1) * w + z.2
    have hi : Integrable (fun w => f (g w)) (gaussianReal 0 1) :=
      (integrable_const ‖f‖).mono' (f.continuous.comp
        (show Continuous g by unfold g; fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    rw [move,indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc 0 t from hz),
      lintegral_map f.continuous.measurable.ennreal_ofReal (by fun_prop)]
    simp only [backward,onTime,indicator_of_mem hz,heat]
    exact ⟨integral_nonneg (fun _ => hf _),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hf _)⟩
  simp [backward,onTime,move,hz]

variable (S : Kernel Ω Z)

def MeanZero (P : Measure Ω) (G : MeasurableSpace Ω) (t : ℝ≥0) (J : Test → Ω → ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Integrable (J (backward t t f)) P ∧
    ∀ B : Set Ω, MeasurableSet[G] B → (∫ ω in B, J (backward t t f) ω ∂P) = 0

lemma reward_int (hS : (∫⁻ ω, S ω univ ∂P) < ∞)
    (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Integrable (fun ω => ∫ z, backward t t f z ∂S ω) P := by
  have h := integrable_toReal_of_lintegral_ne_top
    (Kernel.measurable_coe S MeasurableSet.univ).aemeasurable hS.ne
  apply (h.const_mul ‖f‖).mono'
    ((backward_good t t f).1.stronglyMeasurable.integral_kernel (κ:=S)).aestronglyMeasurable
  filter_upwards [ae_lt_top (Kernel.measurable_coe S MeasurableSet.univ) hS.ne] with ω hw
  letI : IsFiniteMeasure (S ω) := ⟨hw⟩
  exact norm_integral_le_of_norm_le_const (μ:=S ω) (ae_of_all _ (backward_bound t t f))

lemma reward_finite (hS : (∫⁻ ω, S ω univ ∂P) < ∞) (t : ℝ≥0) (B : Set Ω) :
    IsFiniteMeasure (((P.restrict B).bind S).bind (move t)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (move_meas t).aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono (move_mass t))
  rw [lintegral_const,one_mul,Measure.bind_apply MeasurableSet.univ S.measurable.aemeasurable]
  exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hS


/-- The noise is centered only on events of the cut sigma field. This
is enough to equate the two mixture measures on each such event. -/
theorem mean_law [IsProbabilityMeasure P] (h : Noise P J)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) (w : Prefix S P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun q => X q ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (hm : Measurable (X t)) (hS : (∫⁻ ω, S ω univ ∂P) < ∞)
    (hj : MeanZero P G t J) {B : Set Ω} (hB : MeasurableSet[G] B) :
    ((P.restrict B).bind S).bind (move t) =
      (P.restrict B).bind (fun ω => (X t ω : Measure ℝ)) := by
  letI := reward_finite S hS t B
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro g
  let f : ℝ →ᵇ ℝ :=
    ⟨⟨fun x => (g x : ℝ),NNReal.continuous_coe.comp g.continuous⟩,g.map_bounded'⟩
  have hf : ∀ x, 0 ≤ f x := fun _ => NNReal.coe_nonneg _
  have hmn : Measurable (fun x => (g x : ℝ≥0∞)) := g.continuous.measurable.coe_nnreal_ennreal
  have mx : Measurable (fun ω => (X t ω : Measure ℝ)) :=
    (show Measurable (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ)) from measurable_subtypeVal).comp hm
  let V := fun ω => ∫ z, backward t t f z ∂S ω
  let U := fun ω => pair (X t ω) f
  have hv : Integrable V P := reward_int S hS t f
  have hu : U =ᵐ[P] J (backward t t f) + V := terminal S h fin w hc hi ht f
  have iu : Integrable U P := ((hj f).1.add hv).congr hu.symm
  have e : (∫ ω in B, U ω ∂P) = ∫ ω in B, V ω ∂P := by
    rw [integral_congr_ae (ae_restrict_of_ae hu),integral_add' ((hj f).1.integrableOn)
      hv.integrableOn,(hj f).2 B hB,zero_add]
  have hU : ∀ ω, 0 ≤ U ω := fun _ => integral_nonneg hf
  have hV : ∀ ω, 0 ≤ V ω := fun _ => integral_nonneg fun z => (positive_back t f hf z).1
  have h1 (x) : ENNReal.ofReal (f x) = (g x : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have mm : Measurable (fun z => ∫⁻ x, (g x : ℝ≥0∞) ∂move t z) :=
    (Measure.measurable_lintegral hmn).comp (move_meas t)
  rw [Measure.lintegral_bind (move_meas t).aemeasurable hmn.aemeasurable,
    Measure.lintegral_bind S.measurable.aemeasurable
      mm.aemeasurable,
    Measure.lintegral_bind mx.aemeasurable hmn.aemeasurable]
  calc
    _ = ENNReal.ofReal (∫ ω in B, V ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hv.integrableOn (ae_of_all _ hV)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae fin] with ω hω
      letI : IsFiniteMeasure (S ω) := hω
      unfold V
      rw [ofReal_integral_eq_lintegral_ofReal (good_int (backward_good t t f))
        (ae_of_all _ fun z => (positive_back t f hf z).1)]
      apply lintegral_congr
      intro z
      rw [(positive_back t f hf z).2]
      exact lintegral_congr fun x => (h1 x).symm
    _ = ENNReal.ofReal (∫ ω in B, U ω ∂P) := congrArg ENNReal.ofReal e.symm
    _ = _ := by
      rw [ofReal_integral_eq_lintegral_ofReal iu.integrableOn (ae_of_all _ hU)]
      apply lintegral_congr
      intro ω
      have ifin : Integrable f (X t ω : Measure ℝ) :=
        (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
          (ae_of_all _ f.norm_coe_le_norm)
      unfold U pair
      rw [ofReal_integral_eq_lintegral_ofReal ifin (ae_of_all _ hf)]
      exact lintegral_congr h1

theorem means [IsProbabilityMeasure P] (h : Noise P J)
    (fin : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) (w : Prefix S P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun q => X q ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = 0)
    (ht : t ≤ T) (hm : Measurable (X t)) {q : ℝ} (hq : 1 ≤ q)
    (hsq : (∫⁻ ω, S ω univ ^ q ∂P) < ∞)
    (hG : G ≤ m) (hj : MeanZero P G t J)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let U := fun ω => ∫⁻ x, f x ∂(X t ω : Measure ℝ)
    (∫⁻ ω, U ω ∂P) = (∫⁻ ω, reward S t f ω ∂P) ∧
    condLExp G P U =ᵐ[P] condLExp G P (reward S t f) := by
  let U := fun ω => ∫⁻ x, f x ∂(X t ω : Measure ℝ)
  have hS : (∫⁻ ω, S ω univ ∂P) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono (fun ω =>
      Unified.Regular.Chain.one_add_power hq (S ω univ))) ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hsq⟩
  have mx : Measurable (fun ω => (X t ω : Measure ℝ)) :=
    (show Measurable (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ)) from measurable_subtypeVal).comp hm
  have mm : Measurable (fun z => ∫⁻ x, f x ∂move t z) :=
    (Measure.measurable_lintegral hf).comp (move_meas t)
  have he (B : Set Ω) (hB : MeasurableSet[G] B) :
      (∫⁻ ω in B, U ω ∂P) = ∫⁻ ω in B, reward S t f ω ∂P := by
    unfold U
    rw [← Measure.lintegral_bind mx.aemeasurable hf.aemeasurable,
      ← mean_law S h fin w hc hi ht hm hS hj hB,
      Measure.lintegral_bind (move_meas t).aemeasurable hf.aemeasurable,
      Measure.lintegral_bind S.measurable.aemeasurable
        mm.aemeasurable]
    apply lintegral_congr
    intro ω
    simp_rw [move_test t _ hf]
    exact lintegral_indicator (measurable_fst measurableSet_Ioc) _
  constructor
  · simpa using he univ MeasurableSet.univ
  apply ae_eq_condLExp hG P _ (measurable_condLExp G P U)
  intro B hB
  rw [setLIntegral_condLExp hG P U hB,he B hB]

end SHEUnified.Group11.Source
