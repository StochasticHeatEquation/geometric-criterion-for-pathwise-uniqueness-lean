import Unified.Local19.AbsorptionSignHeat
noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology NNReal ENNReal
namespace Unified.Local19.AbsorptionSign
variable {δ s t h : ℝ} {a : Source}


def mat (δ : ℝ) (a : Source) (t : ℝ) (p : Plane) :=
  K (δ*(t-p.1)) (row a p.1) p.2

def flow (δ : ℝ) (a : Source) (t x : ℝ) :=
  ∫ v, mat δ a t (v,x)

def recent (δ : ℝ) (a : Source) (s t x : ℝ) :=
  ∫ v in Ioc s t, mat δ a t (v,x)

theorem mat_meas (ma : Measurable a) (δ : ℝ) :
    Measurable (Function.uncurry (mat δ a)) := by
  unfold Function.uncurry mat K row
  have m : Measurable
    (fun z : (ℝ × Plane) × ℝ => heatKernel (δ*(z.1.1-z.1.2.1)) (z.1.2.2-z.2) *
      a (z.1.2.1,z.2)) :=
    (mkern (by fun_prop) (by fun_prop)).mul (ma.comp (by fun_prop))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem flow_meas (ma : Measurable a) (δ : ℝ) :
    Measurable (Function.uncurry (flow δ a)) :=
  ((mat_meas ma δ).comp (show Measurable (fun z : Plane × ℝ =>
    (z.1.1,z.2,z.1.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

theorem mat_zero (hd : 0 < δ) {v : ℝ} (h : t ≤ v) (x : ℝ) :
    mat δ a t (v,x) = 0 := by
  have n := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h))
  simp [mat,K,heatKernel,n]

theorem rows (i : Integrable a) : ∀ᵐ t ∂volume, Integrable (row a t) :=
  (show Integrable a (volume.prod volume) from i).prod_right_ae

theorem rows_int (i : Integrable a) : Integrable (fun t => N (row a t)) :=
  (show Integrable a (volume.prod volume) from i).integral_norm_prod_left

theorem rows_bound (hd : 0 < δ) (i : Integrable a) (t : ℝ) :
    ∀ᵐ v ∂volume, Integrable (row (mat δ a t) v) ∧
      N (row (mat δ a t) v) ≤ N (row a v) := by
  filter_upwards [rows i] with v iv
  rcases lt_or_ge v t with l|l
  · have r := contract (f:=row a v) (mul_pos hd (sub_pos.mpr l)) iv
    rw [show row (mat δ a t) v = K (δ*(t-v)) (row a v) from funext fun _ => rfl]
    exact r
  · have e : row (mat δ a t) v = fun _ => 0 := funext (mat_zero hd l)
    rw [e]
    exact ⟨integrable_zero _ _ _,by simpa [N] using
      (integral_nonneg fun x => abs_nonneg (row a v x) : 0 ≤ N (row a v))⟩

theorem mat_int (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (t : ℝ) :
    Integrable (mat δ a t) (volume.prod volume) := by
  have m : Measurable (mat δ a t) := by
    have r := (mat_meas ma δ).comp (show Measurable (fun p : Plane => (t,p)) by fun_prop)
    simp only [Function.comp_def,Function.uncurry] at r
    exact r
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨(rows_bound hd i t).mono
    (fun _ h => h.1), (rows_int i).mono_nonneg
      m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_⟩
  exact (rows_bound hd i t).mono fun _ h => h.2

theorem mat_set_int (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (t : ℝ)
    (A : Set ℝ) : Integrable (mat δ a t) ((volume.restrict A).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (mat_int hd ma i t).integrableOn

theorem flow_bound (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (t : ℝ) :
    Integrable (flow δ a t) ∧ N (flow δ a t) ≤ N a := by
  have j := mat_int hd ma i t
  refine ⟨j.integral_prod_right,?_⟩
  have b := integral_mono_ae j.integral_norm_prod_left (rows_int i)
    ((rows_bound hd i t).mono fun _ h => h.2)
  unfold N at *
  change _ ≤ ∫ p, |a p| ∂volume.prod volume
  rw [integral_prod (fun p => |a p|) (show Integrable _ (volume.prod volume) from i.abs)]
  rw [integral_integral_swap (f:=fun v x => ‖mat δ a t (v,x)‖) j.norm] at b
  exact (integral_mono j.integral_prod_right.abs j.integral_norm_prod_right
    (fun _ => abs_integral_le_integral_abs)).trans b

theorem recent_bound (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (s t : ℝ) :
    Integrable (recent δ a s t) ∧ N (recent δ a s t) ≤ ∫ v in Ioc s t, N (row a v) := by
  have j := mat_set_int hd ma i t (Ioc s t)
  refine ⟨j.integral_prod_right,?_⟩
  have b := integral_mono_ae j.integral_norm_prod_left (rows_int i).integrableOn
    (ae_restrict_of_ae ((rows_bound hd i t).mono fun _ h => h.2))
  rw [integral_integral_swap (f:=fun v x => ‖mat δ a t (v,x)‖) j.norm] at b
  exact (integral_mono j.integral_prod_right.abs j.integral_norm_prod_right
    (fun _ => abs_integral_le_integral_abs)).trans b

theorem old (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (h : s < t) (x : ℝ) :
    K (δ*(t-s)) (flow δ a s) x = ∫ v in Iic s, mat δ a t (v,x) := by
  have hp := mul_pos hd (sub_pos.mpr h)
  have j := mat_int hd ma i s
  have r : Integrable (fun p : Plane =>
      heatKernel (δ*(t-s)) (x-p.2) * mat δ a s p) (volume.prod volume) := by
    refine (j.norm.const_mul (heatKernel (δ*(t-s)) 0)).mono'
      ((mkern measurable_const (measurable_const.sub measurable_snd)).aestronglyMeasurable.mul
        j.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hp _) (norm_nonneg _)
  unfold K flow
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y v => heatKernel (δ*(t-s)) (x-y) *
    mat δ a s (v,y)) r.swap]
  have eq : (Iio s) =ᵐ[volume] Iic s := Iio_ae_eq_Iic
  rw [← Measure.restrict_congr_set eq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iio s)
    (f := fun v => ∫ y, heatKernel (δ*(t-s)) (x-y) * mat δ a s (v,y)) (by
      intro v hv
      simp_rw [mat_zero (a:=a) hd (not_lt.mp hv : s ≤ v),mul_zero,integral_zero])]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (rows i),ae_restrict_mem measurableSet_Iio] with v iv hv
  have e := semigroup hp (mul_pos hd (sub_pos.mpr (mem_Iio.mp hv))) iv x
  rw [show δ*(t-s)+δ*(s-v) = δ*(t-v) by ring] at e
  exact e

theorem increment (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (h : s < t) :
    ∀ᵐ x ∂volume, flow δ a t x =
      K (δ*(t-s)) (flow δ a s) x + recent δ a s t x := by
  filter_upwards [(mat_int hd ma i t).prod_left_ae] with x ix
  rw [old hd ma i h, recent,← setIntegral_union
    (show Disjoint (Iic s) (Ioc s t) from disjoint_left.mpr fun _ l r => not_lt.mpr l r.1)
    measurableSet_Ioc ix.integrableOn ix.integrableOn,Iic_union_Ioc_eq_Iic h.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv =>
      mat_zero (a:=a) hd (le_of_not_ge hv : t ≤ v) x)]
  rfl

theorem recent_lag (δ : ℝ) (a : Source) (t : ℝ) (hh : 0 < h) (x : ℝ) :
    recent δ a (t-h) t x = ∫ r in Ioc 0 h, lag δ a r (t,x) := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := h)
    (fun v => mat δ a t (v,x)) t
  rw [sub_zero,intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_of_le (sub_le_self _ hh.le)] at e
  rw [recent,← e]
  simp only [lag,mat,sub_sub_cancel]

end Unified.Local19.AbsorptionSign
