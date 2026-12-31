import CMWhiteCharge

/-! One half of a uniform average is the normalized source mass.
Use a cutoff at the mass itself to bound the q-th power by an
average of translated densities raised only to gamma*q. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DotCM.Mix
open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active active_bounds cutoff_estimate)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {s : ℝ≥0}
    {ξ γ q R M N m₀ : ℝ} {u v : Ω × Z → ℝ}

def average (u : Ω × Z → ℝ) (ω : Ω) := ∫ z, u (ω,z) ∂boxLaw

def powerMean (u : Ω × Z → ℝ) (q : ℝ) := average (fun p => u p ^ q)

def response (v : Ω × Z → ℝ) (ξ γ : ℝ) (p : Ω × Z) := active ξ γ (v p)

theorem charge_average (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p) (ω : Ω) :
    average (response v ξ γ) ω = 2 * (whiteCharge ξ γ mv ω univ).toReal := by
  let g := fun z => 4 * active ξ γ (v (ω,z))
  have ig : 0 ≤ᵐ[area] g :=
    ae_of_all _ fun z => mul_nonneg (by norm_num) (active_bounds hξ hg.le hg'.le (hv _)).1
  have mg : Measurable g := by
    have m1 := mv.comp (measurable_const (a:=ω) |>.prodMk (measurable_id (α:=Z)))
    unfold g active
    fun_prop
  have e := integral_eq_lintegral_of_nonneg_ae ig mg.aestronglyMeasurable
  dsimp only [whiteCharge,Kernel.coe_mk]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change average (response v ξ γ) ω = 2 * (∫⁻ z, ENNReal.ofReal (g z) ∂area).toReal
  rw [← e,average,boxLaw,integral_smul_measure]
  unfold g response
  rw [integral_const_mul]
  norm_num
  ring

theorem power_cut {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (hq : 1 < q) :
    r ≤ t + t^(1-q)*r^q := by
  rcases le_total r t with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h0 := ht.trans_le h
    apply le_add_of_nonneg_of_le ht.le
    calc
      _ = r^(1-q)*r^q := by rw [← Real.rpow_add h0,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ht h (by linarith)) (by positivity)

theorem response_cut {r t : ℝ} (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1)
    (hr : 0 ≤ r) (ht : 0 < t) (hq : 1 < q) :
    active ξ γ r ≤ t + t^(1-q)*r^(γ*q) := by
  rw [Real.rpow_mul hr]
  exact (active_bounds hξ hg.le hg'.le hr).2.trans (power_cut (by positivity) ht hq)

theorem response_int (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p) (ω : Ω)
    (iv : Integrable (fun z => v (ω,z) ^ (γ*q)) boxLaw) :
    Integrable (fun z => response v ξ γ (ω,z)) boxLaw := by
  have me : Measurable (fun z : Z => v (ω,z)) := mv.comp (measurable_const.prodMk measurable_id)
  have mg : Measurable (fun z => response v ξ γ (ω,z)) := by unfold response active; fun_prop
  refine ((integrable_const (1:ℝ)).add iv).mono' mg.aestronglyMeasurable ?_
  filter_upwards with z
  unfold response
  rw [Real.norm_of_nonneg (active_bounds hξ hg.le hg'.le (hv _)).1]
  simpa only [Real.one_rpow,one_mul,Pi.add_apply] using response_cut hξ hg hg' (hv (ω,z)) zero_lt_one hq

end DotCM.Mix
#check @DotCM.Mix.charge_average
#print axioms DotCM.Mix.charge_average
#check @DotCM.Mix.power_cut
#print axioms DotCM.Mix.power_cut
#check @DotCM.Mix.response_cut
#print axioms DotCM.Mix.response_cut
#check @DotCM.Mix.response_int
#print axioms DotCM.Mix.response_int
