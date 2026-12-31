import Group15V2.Reflected
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

def full (p : Scheme) (μ : Start) (z : Plane) := max 0 (p.flow μ z.1 z.2)
def src (p : Scheme) (μ : Start) (z : Plane) :=
  gain univ p.n p.ξ p.γ p.c p.C z.2 (full p μ z)

theorem gain_bound (p : Scheme) : p.c * (p.γ * p.ξ ^ (p.γ-1)) ≤ p.C :=
  le_add_of_nonneg_left zero_le_one

theorem full_pos (p : Scheme) (μ : Start) (z : Plane) : 0 ≤ full p μ z := le_max_left .. 

theorem free (p : Scheme) (hu : p.A = univ) (μ : Start) (z : Plane) :
    Integrable (src p μ) (kernel (freeWeight p.C) z) ∧
    Real.exp (-p.C*z.1) * HeatStart.evolve μ z.1 z.2 +
      (∫ q, src p μ q ∂kernel (freeWeight p.C) z) ≤ full p μ z := by
  rcases z with ⟨t,x⟩
  let W := freeWeight p.C (t,x)
  have mw : Measurable W := by
    unfold W freeWeight heatKernel
    apply Measurable.ennreal_ofReal
    refine Measurable.ite (measurable_fst (measurableSet_Ioo (a:=(0:ℝ)) (b:=t))) ?_ measurable_const
    refine Measurable.mul (by fun_prop) (Measurable.ite (measurableSet_lt (measurable_const (a:=(0:ℝ))) ((measurable_const (a:=t)).sub measurable_fst)) ?_ measurable_const)
    fun_prop
  have fw : ∀ᵐ q ∂(volume : Measure Plane), W q < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ms : Measurable (src p μ) := by
    have h : Measurable (full p μ) := measurable_const.max (p.joint.sectionMeas μ)
    exact (measurable_const.mul h).sub (measurable_const.mul
      ((measurable_cutoff MeasurableSet.univ _ _ _).comp (measurable_snd.prodMk h)))
  let f := fun q : Plane => (W q).toReal * src p μ q
  let b := p.source p.correction μ
  have hb : Strip b := p.source_strip p.good_limit μ
  let E := HeatStart.evolve μ t x
  let J := fun r => Real.exp (-p.C*(t-r)) * (p.C * E) -
      Real.exp (-p.C*(t-r)) * smoothed b t x r
  have ji : IntegrableOn J (Ioo 0 t) :=
    Integrable.sub ((Continuous.integrableOn_Icc
      (show Continuous (fun r => Real.exp (-p.C*(t-r)) * (p.C * E)) by fun_prop)).mono_set
        Ioo_subset_Icc_self) (hb.weighted p.Cpos.le t x)
  have aux (r : ℝ) : Integrable (fun y => f (r,y)) ∧
      (∫ y, f (r,y)) = (Ioo 0 t).indicator J r := by
    by_cases hr : r ∈ Ioo 0 t
    · have ht := sub_pos.mpr hr.2
      have hi : Integrable (fun y => heatKernel (t-r) (x-y) * HeatStart.evolve μ r y) :=
        (HeatStart.integrable μ hr.1).bdd_mul
          ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
            exact heatKernel_le_at_zero ht _)
      have e : (fun y => f (r,y)) = fun y =>
          (Real.exp (-p.C*(t-r)) * (p.C * (heatKernel (t-r) (x-y) * HeatStart.evolve μ r y))) -
          Real.exp (-p.C*(t-r)) * (heatKernel (t-r) (x-y) * b r y) := by
        funext y
        have hn := mul_nonneg (Real.exp_pos (-p.C*(t-r))).le (heatKernel_nonneg (t-r) (x-y))
        simp only [f,W,freeWeight,hr.1,hr.2,and_self,ite_true,ENNReal.toReal_ofReal hn,
          src,full,max_eq_right (p.nonneg hr.1 y μ),gain,b,Scheme.source,Scheme.react,
          hu]
        simp only [Scheme.flow]
        ring
      rw [e,indicator_of_mem hr]
      have h₁ := (hi.const_mul p.C).const_mul (Real.exp (-p.C*(t-r)))
      have h₂ := (hb.space t x r hr).const_mul (Real.exp (-p.C*(t-r)))
      refine ⟨h₁.sub h₂,?_⟩
      rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
        HeatStart.semigroup μ ht hr.1,sub_add_cancel]
      rfl
    · have h : ¬(0 < r ∧ r < t) := hr
      simp [f,W,freeWeight,h]
  have hf : Integrable f := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff (mw.ennreal_toReal.mul ms).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun r => (aux r).1,?_⟩
    have hn (r y : ℝ) : ‖f (r,y)‖ = f (r,y) :=
      Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (gain_nonneg univ y p.radius p.shift p.power.1 p.power.2 p.drift (gain_bound p)
          (full_pos p μ _)))
    change Integrable (fun r : ℝ => ∫ y : ℝ, ‖f (r,y)‖)
    simp_rw [hn,fun r => (aux r).2]
    exact ji.integrable_indicator measurableSet_Ioo
  refine ⟨(integrable_withDensity_iff_integrable_smul' mw fw).mpr hf,?_⟩
  rw [kernel,integral_withDensity_eq_integral_toReal_smul mw fw]
  change Real.exp (-p.C*t) * E + (∫ q, f q) ≤ full p μ (t,x)
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [integral_prod _ hf]
  simp_rw [fun r => (aux r).2]
  rw [integral_indicator measurableSet_Ioo]
  by_cases ht : 0 < t
  · have hi : IntegrableOn (fun r => Real.exp (-p.C*(t-r)) * (p.C * E)) (Ioo 0 t) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    have e := damp_affine_integral p.C E 0 ht
    simp only [zero_mul,add_zero] at e
    unfold J
    rw [integral_sub hi (hb.weighted p.Cpos.le t x),e]
    apply le_trans _ (le_max_right 0 (p.flow μ t x))
    rw [Scheme.flow,p.fixed μ ht]
    unfold damp b E
    linarith
  · have ez : E = 0 := by simp [E,HeatStart.evolve,heatKernel,ht]
    rw [Ioo_eq_empty_of_le (le_of_not_gt ht),setIntegral_empty,ez,mul_zero,add_zero]
    exact full_pos .. 
end Group15V2.Halfline
