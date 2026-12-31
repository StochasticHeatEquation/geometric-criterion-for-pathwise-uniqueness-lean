import Unified.DotTakeover.Halfline.HalflineFullSeed
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
theorem full_field_nonpos (p : Scheme) (μ : FiniteMeasure ℝ) (M : Tape) {t : ℝ} (ht : ¬0 < t) (x : ℝ) :
    field p μ 0 M t x = 0 := by
  have h (n : ℕ) : iterate p μ 0 n M t x = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      unfold iterate Driven.solve correction
      simp [forcing,Limit.shot,HeatStart.evolve,heatKernel,ht,q,damp,
        show Ioo (0:ℝ) t = ∅ from Ioo_eq_empty_of_le (le_of_not_gt ht),
        show ∀ a : Point, ¬ t - (a.1:ℝ) > 0 from fun a => by
          have ha : 0 ≤ (a.1:ℝ) := NNReal.zero_le_coe
          linarith [le_of_not_gt ht]]
      have hz (j : ℕ) : q p (forcing p μ 0 M (iterate p μ 0 n M)) j t x = 0 := by
        cases j with
        | zero => rfl
        | succ j => simp [q,damp,Ioo_eq_empty_of_le (le_of_not_gt ht)]
      simp_rw [hz]
      exact ciSup_const
  unfold field
  simp_rw [h]
  exact limsup_const 0

theorem full_field_nonneg (p : Scheme) (μ : FiniteMeasure ℝ) {M : Tape} (hs : Sparse M) (t x : ℝ) :
    0 ≤ field p μ 0 M t x := by
  by_cases ht : 0 < t
  · exact (finite_solution_nonneg p μ le_rfl hs ht x).1
  · rw [full_field_nonpos p μ M ht x]

theorem free_weight_meas (C : ℝ) (q : Plane) : Measurable (freeWeight C q) := by
  unfold freeWeight heatKernel
  apply Measurable.ennreal_ofReal
  refine Measurable.ite (measurable_fst (measurableSet_Ioo (a:=(0:ℝ)) (b:=q.1))) ?_ measurable_const
  refine Measurable.mul (by fun_prop)
    (Measurable.ite (measurableSet_lt (measurable_const (a:=0)) ((measurable_const (a:=q.1)).sub measurable_fst)) ?_ measurable_const)
  fun_prop

theorem full_gain_free (p : Scheme) (hu : p.A = univ) (μ : FiniteMeasure ℝ)
    {M : Tape} (hs : Sparse M) (q : Plane) :
    Integrable (gainProfile p (field p μ 0 M)) (kernel (freeWeight p.C) q) ∧
    fullSeed p μ M (field p μ 0 M) q +
      (∫ z, gainProfile p (field p μ 0 M) z ∂kernel (freeWeight p.C) q) = field p μ 0 M q.1 q.2 := by
  rcases q with ⟨t,x⟩
  let v := field p μ 0 M
  let h := forcing p μ 0 M v
  let b := Driven.src p h (correction p h)
  have hm : Measurable (Function.uncurry h) :=
    (forcing_meas p μ 0 (field_meas p μ 0)).comp (f:=fun z => (M,z)) (measurable_const.prodMk measurable_id)
  have he : Excessive h := forcing_nonneg p μ le_rfl hs v
  have hb : Strip b := source_strip hm (q_final p hm)
  have hv : Measurable (Function.uncurry v) :=
    (field_meas p μ 0).comp (f:=fun z => (M,z)) (measurable_const.prodMk measurable_id)
  obtain ⟨s,hS⟩ := hs
  have hs' : Sparse M := ⟨s,hS⟩
  have hsolve (r : ℝ) (hr : 0 < r) (y : ℝ) : v r y = solve p h r y :=
    (stabilize p μ 0 s (hS.mono fun _ hz _ => hz) hr y).2
  let W := freeWeight p.C (t,x)
  have mw : Measurable W := free_weight_meas p.C (t,x)
  have fw : ∀ᵐ q ∂(volume : Measure Plane), W q < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let f := fun q : Plane => (W q).toReal * gainProfile p v q
  let J := fun r => Real.exp (-p.C*(t-r))*smoothed (fun s y => p.C*h s y) t x r -
    Real.exp (-p.C*(t-r))*smoothed b t x r
  have Hh := excessive_const_mul p.Cpos.le he
  have mHh : Measurable (Function.uncurry (fun r y => p.C * h r y)) := measurable_const.mul hm
  have ji : IntegrableOn J (Ioo 0 t) :=
    (excessive_weighted mHh Hh p.Cpos.le t x).sub (hb.weighted p.Cpos.le t x)
  have aux (r : ℝ) : Integrable (fun y => f (r,y)) ∧
      (∫ y, f (r,y)) = (Ioo 0 t).indicator J r := by
    by_cases hr : r ∈ Ioo 0 t
    · have e : (fun y => f (r,y)) = fun y =>
          Real.exp (-p.C*(t-r)) * (heatKernel (t-r) (x-y) * (p.C * h r y)) -
          Real.exp (-p.C*(t-r)) * (heatKernel (t-r) (x-y) * b r y) := by
        funext y
        have hn := mul_nonneg (Real.exp_pos (-p.C*(t-r))).le (heatKernel_nonneg (t-r) (x-y))
        simp only [f,W,freeWeight,hr.1,hr.2,and_self,ite_true,ENNReal.toReal_ofReal hn,
          gainProfile,gain,b,Driven.src,Driven.react,hsolve r hr.1 y,Driven.solve,hu]
        ring
      rw [e,indicator_of_mem hr]
      have h₁ := (Hh.space t r hr x).const_mul (Real.exp (-p.C*(t-r)))
      have h₂ := (hb.space t x r hr).const_mul (Real.exp (-p.C*(t-r)))
      refine ⟨h₁.sub h₂,?_⟩
      rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul]
      rfl
    · have h' : ¬(0 < r ∧ r < t) := hr
      simp [f,W,freeWeight,h']
  have hf : Integrable f := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff (mw.ennreal_toReal.mul (gainProfile_meas p hv)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun r => (aux r).1,?_⟩
    have hn (r y : ℝ) : ‖f (r,y)‖ = f (r,y) :=
      Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (gainProfile_nonneg p _ (full_field_nonneg p μ hs' r y)))
    change Integrable (fun r : ℝ => ∫ y : ℝ, ‖f (r,y)‖)
    simp_rw [hn,fun r => (aux r).2]
    exact ji.integrable_indicator measurableSet_Ioo
  refine ⟨(integrable_withDensity_iff_integrable_smul' mw fw).mpr hf,?_⟩
  rw [kernel,integral_withDensity_eq_integral_toReal_smul mw fw]
  change fullSeed p μ M v (t,x) + (∫ z, f z) = v t x
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [integral_prod _ hf]
  simp_rw [fun r => (aux r).2]
  rw [integral_indicator measurableSet_Ioo]
  unfold J
  rw [integral_sub (excessive_weighted mHh Hh p.Cpos.le t x) (hb.weighted p.Cpos.le t x)]
  change fullSeed p μ M v (t,x) + (damp p.C (fun r y => p.C*h r y) t x - damp p.C b t x) = v t x
  rw [full_seed_damp p μ hs' v (t,x)]
  by_cases ht : 0 < t
  · rw [← q_fixed p hm ht x,hsolve t ht x]
    unfold Driven.solve
    change fullSeed p μ M v (t,x) + (h t x - fullSeed p μ M v (t,x) - correction p h t x) = _
    ring
  · have hz : h t x = 0 := by
      unfold h forcing Limit.shot HeatStart.evolve
      simp [heatKernel,ht,show ∀ a : Point, ¬ (a.1:ℝ) < t from fun a => by
        have ha : 0 ≤ (a.1:ℝ) := NNReal.zero_le_coe
        linarith [le_of_not_gt ht]]
    have hd : damp p.C b t x = 0 := by simp [damp, Ioo_eq_empty_of_le (le_of_not_gt ht)]
    rw [show v t x = 0 from full_field_nonpos p μ M ht x,hd]
    change fullSeed p μ M v (t,x) + (h t x - fullSeed p μ M v (t,x) - 0) = 0
    rw [hz]
    ring

#print axioms full_field_nonneg
#print axioms full_gain_free
end SHEClosed.Actual.Takeover.Halfline
