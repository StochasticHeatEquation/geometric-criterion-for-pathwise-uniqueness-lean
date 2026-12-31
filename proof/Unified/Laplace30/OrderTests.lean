import Unified.Theory15.WeakRecord
import Unified.Local18.BorelMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Finite-measure observations and removal of a finite discontinuity set.
The input for this part is the heat mean at the single observation time. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder

abbrev State := FiniteMeasure ℝ
abbrev Terminal := State → Measure State

def obs (f : ℝ → ℝ) (μ : State) := ∫ x, f x ∂μ.toMeasure
def payoff (f : ℝ → ℝ) (μ : State) := exp (-(obs f μ))
def value (P : Terminal) (f : ℝ → ℝ) (μ : State) := ∫ η, payoff f η ∂P μ

def heatValue (T : ℝ≥0) (ν : State) (g : ℝ → ℝ) :=
  ∫ y, (∫ x, heatKernel T (x-y) * g x) ∂ν.toMeasure

structure Test (f : ℝ → ℝ) (L : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ L

variable {f : ℝ → ℝ} {L : ℝ}

theorem Test.norm (hf : Test f L) (x : ℝ) : ‖f x‖ ≤ L :=
  (Real.norm_of_nonneg (hf.nonneg x)).le.trans (hf.bound x)

theorem Test.int (hf : Test f L) (μ : State) : Integrable f μ.toMeasure :=
  .of_bound hf.measurable.aestronglyMeasurable L (ae_of_all _ hf.norm)

theorem Test.obs_meas (hf : Test f L) : Measurable (obs f) := by
  have h : Measurable (fun μ : State => μ.toMeasure) := measurable_subtypeVal
  have e : obs f = fun μ : State => (∫⁻ x, ENNReal.ofReal (f x) ∂μ.toMeasure).toReal :=
    funext fun μ => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf.nonneg)
      hf.measurable.aestronglyMeasurable
  rw [e]
  exact ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp h).ennreal_toReal

theorem Test.obs_nn (hf : Test f L) (μ : State) : 0 ≤ obs f μ := integral_nonneg hf.nonneg

theorem Test.payoff_le (hf : Test f L) (μ : State) : payoff f μ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (hf.obs_nn μ))

theorem Test.payoff_int (hf : Test f L) (Q : Measure State) [IsFiniteMeasure Q] :
    Integrable (payoff f) Q := by
  refine .of_bound (hf.obs_meas.neg.exp).aestronglyMeasurable 1 ?_
  filter_upwards with μ
  rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
  exact hf.payoff_le μ

def StartConvex (F : State → ℝ) : Prop :=
  ∀ μ ν : State, ∀ a b : ℝ≥0, a + b = 1 →
    F (a • μ + b • ν) ≤ (a:ℝ) * F μ + (b:ℝ) * F ν

def Multiplies (F : State → ℝ) : Prop := ∀ μ ν, F μ * F ν ≤ F (μ+ν)


def OrdinaryMean (P : Terminal) (T : ℝ≥0) : Prop :=
  ∀ μ : State, ∀ f L, Test f L → Integrable (obs f) (P μ) ∧
    (∫ η, obs f η ∂P μ) = heatValue T μ f

def UniformDecay (S : Set (ℝ → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ f ∈ S, ∀ x, R ≤ |x| → f x ≤ ε

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {U : State → Paths.Process Ω}

def laws (P : Measure Ω) (U : State → Paths.Process Ω) (T : ℝ≥0) : Terminal :=
  fun μ => P.map (U μ T)

theorem laws_probability (ht : 0 < T) (h : ∀ μ, Local18.HeatLaw P μ (U μ)) (μ : State) :
    IsProbabilityMeasure (laws P U T μ) :=
  (Measure.isProbabilityMeasure_map_iff ((h μ T ht).1.aemeasurable)).mpr inferInstance

omit [IsProbabilityMeasure P] in
theorem laws_mean (ht : 0 < T) (h : ∀ μ, Local18.HeatLaw P μ (U μ)) :
    OrdinaryMean (laws P U T) T := by
  intro μ g C hg
  obtain ⟨hi,he⟩ := Local18.borel_mean (h μ) ht hg.measurable hg.nonneg hg.bound
  have hm : AEMeasurable (U μ T) P := (h μ T ht).1.aemeasurable
  unfold laws
  refine ⟨(integrable_map_measure hg.obs_meas.aestronglyMeasurable hm).mpr hi,?_⟩
  rw [integral_map hm hg.obs_meas.aestronglyMeasurable]
  exact he

omit [IsProbabilityMeasure P] in
theorem law_value {μ : State} (ht : 0 < T) (h : Local18.HeatLaw P μ (U μ))
    (hf : Test f L) :
    value (laws P U T) f μ = ∫ ω, payoff f (U μ T ω) ∂P :=
  integral_map (h T ht).1.aemeasurable hf.obs_meas.neg.exp.aestronglyMeasurable

theorem order_test_limit {P : Terminal} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (_hf : Test f L) (g : ℕ → ℝ → ℝ)
    (hg : ∀ n, Test (g n) L)
    (ht : ∀ μ, ∀ᵐ η ∂P μ, ∀ᵐ y ∂η.toMeasure, Tendsto (fun n => g n y) atTop (𝓝 (f y)))
    (h : ∀ n, StartConvex (value P (g n)) ∧ Multiplies (value P (g n))) :
    StartConvex (value P f) ∧ Multiplies (value P f) := by
  have hlim (μ : State) : Tendsto (fun n => value P (g n) μ) atTop (𝓝 (value P f μ)) := by
    let := hp μ
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((hg n).payoff_int _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with η
      rw [payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hg n).payoff_le _
    · filter_upwards [ht μ] with η hη
      have ha : Tendsto (fun n => obs (g n) η) atTop (𝓝 (obs f η)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => L)
          (fun n => (hg n).measurable.aestronglyMeasurable) (integrable_const _) ?_ hη
        intro n
        filter_upwards with y
        rw [Real.norm_of_nonneg ((hg n).nonneg _)]
        exact (hg n).bound _
      exact (Real.continuous_exp.tendsto _).comp ha.neg
  constructor
  · intro μ ν a b hab
    exact le_of_tendsto_of_tendsto' (hlim _) (((hlim μ).const_mul (a:ℝ)).add
      ((hlim ν).const_mul (b:ℝ))) (fun n => (h n).1 μ ν a b hab)
  · intro μ ν
    exact le_of_tendsto_of_tendsto' ((hlim μ).mul (hlim ν)) (hlim _) (fun n => (h n).2 μ ν)

def damp (D : Finset ℝ) (n : ℕ) (x : ℝ) :=
  ∏ t ∈ D, min 1 ((n:ℝ)*|x-t|)

theorem damp_unit (D : Finset ℝ) (n : ℕ) (x : ℝ) : damp D n x ∈ Icc (0:ℝ) 1 := by
  have hn (t : ℝ) (_ : t ∈ D) : 0 ≤ min 1 ((n:ℝ)*|x-t|) := by positivity
  exact ⟨Finset.prod_nonneg hn, Finset.prod_le_one₀ hn (fun _ _ => min_le_left ..)⟩

theorem damp_zero {D : Finset ℝ} {x : ℝ} (hx : x ∈ D) (n : ℕ) : damp D n x = 0 := by
  unfold damp
  exact Finset.prod_eq_zero hx (by simp)

theorem damp_off {D : Finset ℝ} {x : ℝ} (hx : x ∉ D) :
    ∀ᶠ n in atTop, damp D n x = 1 := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, min 1 ((n:ℝ)*|x-t|) = 1 := by
    rw [eventually_all_finset]
    intro t ht
    have hpos : 0 < |x-t| := abs_pos.mpr (sub_ne_zero.mpr (by rintro rfl; exact hx ht))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/|x-t|))] with n hn
    exact min_eq_left ((div_le_iff₀ hpos).mp hn)
  filter_upwards [ht] with n hn
  exact Finset.prod_eq_one hn

theorem damp_continuous {D : Finset ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hf : Test f L) (hd : ∀ x ∉ D, ContinuousAt f x) (n : ℕ) :
    Continuous (fun x => damp D n x * f x) := by
  have hc : Continuous (damp D n) := by unfold damp; fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D
  · change Tendsto _ (𝓝 x) (𝓝 (damp D n x * f x))
    rw [damp_zero hx, zero_mul]
    have ht := (hc.tendsto x).mul_const L
    rw [damp_zero hx,zero_mul] at ht
    exact squeeze_zero (fun y => mul_nonneg (damp_unit D n y).1 (hf.nonneg y))
      (fun y => mul_le_mul_of_nonneg_left (hf.bound y) (damp_unit D n y).1) ht
  · exact hc.continuousAt.mul (hd x hx)

theorem OrdinaryMean.no_mass {P : Terminal} {v : ℝ≥0} (hm : OrdinaryMean P v)
    (μ : State) (t : ℝ) : ∀ᵐ η ∂P μ, ∀ᵐ x ∂η.toMeasure, x ≠ t := by
  let g : ℝ → ℝ := ({t} : Set ℝ).indicator (fun _ => (1:ℝ))
  have hg : Test g 1 := by
    refine ⟨measurable_const.indicator (measurableSet_singleton t),
      indicator_nonneg (fun _ _ => zero_le_one),?_⟩
    intro x
    by_cases hx : x ∈ ({t} : Set ℝ)
    · exact (indicator_of_mem hx (fun _ => (1:ℝ))).le
    · unfold g; rw [indicator_of_notMem hx]; exact zero_le_one

  have hs : heatValue v μ g = 0 := by
    have hn (y : ℝ) : (∫ x, heatKernel v (x-y) * g x) = 0 := by
      apply integral_eq_zero_of_ae
      have hne : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff]
      filter_upwards [hne] with x hx
      simp [g,hx]
    unfold heatValue
    simp only [hn,integral_zero]
  obtain ⟨hi,he⟩ := hm μ g 1 hg
  rw [hs] at he
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg.obs_nn) hi).mp he
  filter_upwards [hz] with η hη
  change (∫ x, g x ∂η.toMeasure) = 0 at hη
  rw [show g = ({t} : Set ℝ).indicator (fun _ => (1:ℝ)) from rfl,
    integral_indicator_const _ (measurableSet_singleton t),smul_eq_mul,mul_one,
    measureReal_eq_zero_iff] at hη
  rw [ae_iff]
  simpa using hη

theorem order_finitely_discontinuous {P : Terminal} {v : ℝ≥0} {L : ℝ}
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (hm : OrdinaryMean P v)
    {f : ℝ → ℝ} (hf : Test f L) (ht : UniformDecay {f})
    (D : Finset ℝ) (hd : ∀ x ∉ D, ContinuousAt f x)
    (h : ∀ g, Test g L → UniformDecay {g} → Continuous g →
      StartConvex (value P g) ∧ Multiplies (value P g)) :
    StartConvex (value P f) ∧ Multiplies (value P f) := by
  let g := fun n x => damp D n x * f x
  have hl (n x) : g n x ≤ f x :=
    mul_le_of_le_one_left (hf.nonneg x) (damp_unit D n x).2
  have htest (n) : Test (g n) L :=
    ⟨(damp_continuous hf hd n).measurable,
      fun x => mul_nonneg (damp_unit D n x).1 (hf.nonneg x),
      fun x => (hl n x).trans (hf.bound x)⟩
  refine order_test_limit hp hf g htest ?_ ?_
  · intro μ
    have hD : ∀ᵐ η ∂P μ, ∀ t ∈ D, ∀ᵐ x ∂η.toMeasure, x ≠ t :=
      by rw [eventually_all_finset]; exact fun t _ => hm.no_mass μ t
    filter_upwards [hD] with η hη
    have hD' : ∀ᵐ x ∂η.toMeasure, ∀ t ∈ D, x ≠ t := by
      rw [eventually_all_finset]; exact hη
    filter_upwards [hD'] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [damp_off (D := D) (x := x) (fun hmem => hx x hmem rfl)] with n hn
    simp [g,hn]
  · intro n
    refine h _ (htest n) ?_ (damp_continuous hf hd n)
    intro ε hε
    obtain ⟨R,hR⟩ := ht ε hε
    refine ⟨R,?_⟩
    intro q hq x hx
    rw [mem_singleton_iff] at hq
    rw [hq]
    exact (hl n x).trans (hR f (mem_singleton _) x hx)


theorem finite_discontinuities (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ L)
    (hd : Set.Finite {x | ¬ ContinuousAt f x}) :
    Test f L ∧ ∃ D : Finset ℝ, ∀ x ∉ D, ContinuousAt f x := by
  classical
  refine ⟨⟨measurable_of_countable_not_continuousAt hd.countable,hn,hb⟩,hd.toFinset,?_⟩
  intro x hx
  exact of_not_not (fun h => hx (hd.mem_toFinset.mpr h))

end Unified.Laplace30.DualOrder
