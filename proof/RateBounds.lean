import DynkinLimit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {D : Finset ℤ} {l α ε ξ γ : ℝ} {e x w : State} {κ : Measure ℝ}
    {X : ℝ → Ω → State}

def logRate (D : Finset ℤ) (l α : ℝ) (e : State) (A : ℝ → ℝ) (x w : State) :=
  -(l * ∑ i ∈ D, w i * heat D l x i) +
    l * ∑ i ∈ D, e i * (w i)^α * A (x i)

theorem action_rate (D : Finset ℤ) (l α : ℝ) (e : State) (A : ℝ → ℝ) (x w : State) :
    action D l α e A x w = laplace D l x w * logRate D l α e A x w := by
  unfold action logRate
  ring

theorem field_bound {B f : State → ℝ} {c : ℝ} (h : Law P D T X)
    (hm : Moment P T X f) (hb : Measurable B)
    (hc : ∀ x : State, (∀ i ∈ D, 0 ≤ x i) → ‖B x‖ ≤ f x * c) :
    Integrable (fun z : ℝ × Ω => B (X z.1 z.2)) ((slab 0 T).prod P) := by
  have hme : Measurable (fun z : ℝ × Ω => B (X z.1 z.2)) := hb.comp hm.joint
  have hf (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (fun ω => B (X u ω)) P :=
    ((hm.fixed u hu).mul_const c).mono' (hb.comp (h.obs u hu)).aestronglyMeasurable
      ((h.positive u hu).mono fun ω hω => hc _ hω)
  have ht : ∀ᵐ s ∂slab 0 T, s ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2⟩
  refine (integrable_prod_iff hme.aestronglyMeasurable).mpr
    ⟨ht.mono (fun u hu => hf u hu),?_⟩
  refine (hm.total.mul_const c).mono'
    (hme.stronglyMeasurable.norm.integral_prod_right' (ν := P)).aestronglyMeasurable ?_
  filter_upwards [ht] with u hu
  change ‖∫ ω, ‖B (X u ω)‖ ∂P‖ ≤ (∫ ω, f (X u ω) ∂P) * c
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_mul_const]
  exact integral_mono_ae (hf u hu).norm ((hm.fixed u hu).mul_const c)
    ((h.positive u hu).mono fun ω hω => hc _ hω)
theorem rate_action_measurable (D : Finset ℤ) (l : ℝ) (e : State)
    (hg : 0 ≤ γ) (ha : 0 ≤ α)
    {C : ℝ → ℝ} (hC : Measurable C) :
    Measurable (Function.uncurry (action D l α e C)) := by
  have hh (i : ℤ) : Continuous (fun p : State × State => heat D l p.1 i) := by
    unfold heat ext0
    split_ifs <;> fun_prop
  have hlp : Continuous (Function.uncurry (laplace D l)) := by
    unfold Function.uncurry laplace
    fun_prop
  change Measurable (fun p : State × State =>
    -(l * laplace D l p.1 p.2) * (∑ i ∈ D, p.2 i * heat D l p.1 i) +
    l * laplace D l p.1 p.2 * ∑ i ∈ D, e i * (p.2 i)^α * C (p.1 i))
  have hm : Measurable (fun p : State × State => l * laplace D l p.1 p.2) :=
    measurable_const.mul hlp.measurable
  refine (hm.neg.mul ?_).add (hm.mul ?_)
  · exact (continuous_finsetSum D fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul (hh i)).measurable
  · exact Finset.measurable_fun_sum D fun i _ =>
      (measurable_const.mul (((Real.continuous_rpow_const ha).comp
        ((continuous_apply i).comp continuous_snd)).measurable)).mul
        (hC.comp ((measurable_pi_apply i).comp measurable_fst))

theorem rate_action_bound (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    {C : ℝ → ℝ} (hC : ∀ i ∈ D, 0 ≤ C (x i) ∧ C (x i) ≤ exponent ξ γ α (x i))
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    ‖action D l α e C x w‖ ≤ forwardSize D l ξ γ α x * dualSize D w := by
  have hp : 0 ≤ laplace D l x w := (Real.exp_pos _).le
  have hw1 : 1 ≤ dualSize D w := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcost : 0 ≤ budget D l ξ γ α := by unfold budget lip; positivity
  have hlin : ‖∑ i ∈ D, w i * heat D l x i‖ ≤
      (∑ i ∈ D, ‖heat D l x i‖) * dualSize D w := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)
  have hp' (i : ℤ) (hi : i ∈ D) : 0 ≤ e i := by
    rcases he i hi with ht|ht <;> simp [ht]
  unfold action forwardSize
  rw [add_mul, mul_assoc l (∑ i ∈ D, ‖heat D l x i‖) (dualSize D w)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg hl.le hp)]
    exact mul_le_mul (mul_le_of_le_one_right hl.le (laplace_le_one hl hx hw)) hlin
      (norm_nonneg _) hl.le
  · refine le_trans (b := budget D l ξ γ α) ?_ (le_mul_of_one_le_right hcost hw1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hl.le hp)
      (Finset.sum_nonneg fun i hi => mul_nonneg
        (mul_nonneg (hp' i hi) (Real.rpow_nonneg (hw i hi) _)) (hC i hi).1))]
    unfold budget
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases he i hi with hei|hei
    · rw [hei,zero_mul,zero_mul,mul_zero]
      unfold lip
      positivity
    rw [hei,one_mul,mul_assoc l]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (damp_site hl ha ha' hξ hg hg' hx hw hi)) hl.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC i hi).2
      (Real.rpow_nonneg (hw i hi) _)) hp

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.field_bound
#print axioms Unified.Theory13.DC30.field_bound
#check Unified.Theory13.DC30.rate_action_measurable
#print axioms Unified.Theory13.DC30.rate_action_measurable
#check Unified.Theory13.DC30.rate_action_bound
#print axioms Unified.Theory13.DC30.rate_action_bound
