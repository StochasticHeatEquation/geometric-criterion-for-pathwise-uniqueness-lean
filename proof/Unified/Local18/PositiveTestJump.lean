import Unified.Local18.PathWindow

/-! Apply the original stable equation to a fixed nonnegative compact
test. The integral of the weak drift is continuous from the left. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Gaussian Unified.HeatStart
variable {b : Stable.Index} {D : Stable.MarkedPRM b P F} {γ : ℝ}


/-- Common projection of both formulations of the stable weak equation. -/
def TestLaw (D : Stable.MarkedPRM b P F) (γ : ℝ) (μ : FM) (X : Paths.Process Ω)
    (u : Paths.Field Ω) : Prop :=
  ∀ f, IsTest f → Stable.WeakIdentity D γ μ X u f ∧
    ∀ ω, Measurable (Stable.markField γ u f ω)

theorem testLaw_of_local [F.IsComplete P]
    (eq : ∀ f, IsTest f → Stable.LocalIdentity D γ μ X u f) : TestLaw D γ μ X u := by
  intro f hf
  obtain ⟨hm,I,hi,he⟩ := eq f hf
  exact ⟨⟨hm,I,hi.isIntegral,he⟩,fun _ => hi.predictable.measurable.comp measurable_prodMk_left⟩

theorem testLaw_of_weak (hu : Paths.PredictableField F.predictable u)
    (eq : ∀ f, IsTest f → Stable.WeakIdentity D γ μ X u f) : TestLaw D γ μ X u :=
  fun f hf => ⟨eq f hf,Stable.markField_measurable hu γ hf.1.continuous.measurable⟩

theorem positive_test_jump_of_equation (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (eq : TestLaw D γ μ X u)
    {f : ℝ → ℝ} (hf : IsTest f) (hp : ∀ x, 0 ≤ f x) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      pair (Function.leftLim (fun s => X s ω) t) f ≤ pair (X t ω) f := by
  obtain ⟨⟨_,I,hi,he⟩,hm⟩ := eq f hf
  have pn (z : Ω × Stable.Point) : 0 ≤ Stable.markField γ u f z.1 z.2 :=
    mul_nonneg (mul_nonneg (hp _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right ..)
  filter_upwards [hc,he,ae_all_iff.mpr
    (fun n : ℕ => Trace.integralNoDown hi hm (fun ω p => pn (ω,p)) (n:ℝ≥0))] with ω hy hw hj t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  let v := fun r : ℝ≥0 => pair μ f + (1/2:ℝ) * (∫ s in Ioc (0:ℝ) r, drift X f ω s)
  have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) :=
    tendsto_const_nhds.add ((Trace.primitive_cont (hw t).2.2.1).const_mul _)
  have hx := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le B
    hf.1.continuous hb (hy.tendsto_nhdsLT_leftLim t)
  have htend : Tendsto (fun r => I r ω) (𝓝[<] t)
      (𝓝 (pair (Function.leftLim (fun s => X s ω) t) f - v t)) := by
    refine (hx.sub hv).congr' (Eventually.of_forall fun r => ?_)
    change pair (X r ω) f - v r = I r ω
    rw [show pair (X r ω) f = v r + I r ω from (hw r).2.2.2,add_sub_cancel_left]
  rw [show pair (X t ω) f = v t + I t ω from (hw t).2.2.2,add_comm,← sub_le_iff_le_add]
  by_contra! bad
  obtain ⟨c,hc,hc'⟩ := exists_between bad
  obtain ⟨n,hn⟩ := exists_nat_gt t
  obtain ⟨_,h₁,h₂⟩ := ((hj n t hn.le c hc).and (htend.eventually (lt_mem_nhds hc'))).exists
  exact h₁.not_ge h₂.le

theorem positive_test_jump [F.IsComplete P] (h : Stable.LocalSolution D γ μ X u)
    {f : ℝ → ℝ} (hf : IsTest f) (hp : ∀ x, 0 ≤ f x) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      pair (Function.leftLim (fun s => X s ω) t) f ≤ pair (X t ω) f :=
  positive_test_jump_of_equation h.paths.cadlag (testLaw_of_local h.equation) hf hp hb

def compactHeat (r x : ℝ) (n : ℕ) (y : ℝ) :=
  Clock.test n y * heatKernel r (x-y)

open scoped ContDiff in
theorem compact_heat_test {r : ℝ} (hr : 0 < r) (x : ℝ) (n : ℕ) :
    IsTest (compactHeat r x n) := by
  have hk : ContDiff ℝ ∞ (fun y => heatKernel r (x-y)) := by
    unfold heatKernel
    simp only [ite_eq_left hr]
    fun_prop
  exact ⟨(Clock.test_smooth n).1.mul hk,
    (Clock.test_smooth n).2.mul_right (f' := fun y => heatKernel r (x-y))⟩

theorem compact_heat_bounds {r : ℝ} (hr : 0 < r) (x : ℝ) (n : ℕ) (y : ℝ) :
    0 ≤ compactHeat r x n y ∧ ‖compactHeat r x n y‖ ≤ heatKernel r 0 := by
  have hp := mul_nonneg (Clock.test_nonneg n y) (heatKernel_nonneg r (x-y))
  rw [compactHeat,Real.norm_of_nonneg hp]
  exact ⟨hp,(mul_le_of_le_one_left (heatKernel_nonneg _ _) Clock.bump.le_one).trans
    (heatKernel_le_at_zero hr _)⟩

theorem compact_heat_limit (η : FM) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => pair η (compactHeat r x n)) atTop (𝓝 (evolve η r x)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => heatKernel r 0)
    (fun n => (compact_heat_test hr x n).1.continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun y => (compact_heat_bounds hr x n y).2) (ae_of_all _ ?_)
  intro y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop |y|)] with n hn
  rw [compactHeat,Clock.test_core hn,one_mul]

theorem jump_heat_fixed_of_equation (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (eq : TestLaw D γ μ X u)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      evolve (Function.leftLim (fun s => X s ω) t) r x ≤ evolve (X t ω) r x := by
  filter_upwards [ae_all_iff.mpr (fun n => positive_test_jump_of_equation hc eq (compact_heat_test hr x n)
    (fun y => (compact_heat_bounds hr x n y).1)
    (fun y => (compact_heat_bounds hr x n y).2))] with ω hw t ht
  exact le_of_tendsto_of_tendsto' (compact_heat_limit _ hr x) (compact_heat_limit _ hr x)
    (fun n => hw n t ht)

theorem jump_heat_fixed [F.IsComplete P] (h : Stable.LocalSolution D γ μ X u)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      evolve (Function.leftLim (fun s => X s ω) t) r x ≤ evolve (X t ω) r x :=
  jump_heat_fixed_of_equation h.paths.cadlag (testLaw_of_local h.equation) hr x

end Unified.Local18
