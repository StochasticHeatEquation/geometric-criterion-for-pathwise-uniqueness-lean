import Unified.DotTakeover.G04WeakR11

open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.ArcTest
variable {t a c α K : ℝ} {f : ℝ → ℝ} {μ : Iterate.Space} {W : Iterate.Family}
    {A : Set ℝ} {r s T : ℝ≥0}

theorem bdd_ind (A : Set ℝ) (x : ℝ) : ‖A.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem K_ind (hA : MeasurableSet A) (d y : ℝ) :
    Kt (A.indicator (fun _ => 1)) d y = ∫ x in A, heatKernel d (y-x) := by
  rw [Kt,← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx,heat_symm d x y]

theorem probe_meas (T : ℝ≥0) (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ℝ => probe T A 0 p.1 p.2) :=
  (probe_good T hA).1.comp ((measurable_const (a:=(0:ℝ))).prodMk measurable_id)

theorem pb (T : ℝ≥0) (hA : MeasurableSet A) (t y : ℝ) : ‖probe T A 0 t y‖ ≤ 1 := by
  have h := (probe_good T hA).2 0 le_rfl t y
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem contract (hA : MeasurableSet A) (ht : t ≤ T) (ha : 0 < a) (y : ℝ) :
    Kt (probe T A 0 t) a y = probe T A 0 (t-a) y := by
  have hl : t-a < (T:ℝ) := (sub_lt_self _ ha).trans_le ht
  rcases eq_or_lt_of_le ht with ht|ht
  · subst t
    simp only [Kt,probe,lt_self_iff_false,ite_false,hl,ite_true,sub_sub_cancel]
    exact K_ind hA a y
  have h := sub_pos.mpr ht
  have hi := joint_integrable (kernel_int ha y) (measurable_const (a:=(T:ℝ)-t)) measurable_id
    (ae_of_all _ fun _ => h)
  have eq := pair (l:=fun _ => (T:ℝ)-t) (y:=id) (g:=fun x => heatKernel a (x-y)) hi
    ((measurable_const (a:=(1:ℝ))).indicator hA) (bdd_ind A)
  simp only [id_eq,K_ind hA, integral_heatKernel_mul_heatKernel h ha] at eq
  simp only [probe,ht,hl,ite_true,Kt,show (T:ℝ)-(t-a) = T-t+a by ring]
  rw [← K_ind hA, Kt]
  rw [eq]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

theorem heat_probe (μ : Iterate.Space) (hA : MeasurableSet A) (hs : s ≤ T) :
    (heat μ (T-s)).real A = ∫ y, probe T A 0 s y ∂μ.toMeasure := by
  rcases eq_or_lt_of_le hs with hs|hs
  · subst s
    simp only [tsub_self,heat,probe,ite_true,lt_self_iff_false,ite_false]
    exact (integral_indicator_one (μ:=μ.toMeasure) hA).symm
  have ht := tsub_pos_of_lt hs
  rw [heat,ite_eq_right ht.ne',Measure.real_def,withDensity_apply _ hA,←
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (HeatStart.nonneg μ ((T-s:ℝ≥0):ℝ)))
      (HeatStart.integrable μ (show 0 < ((T-s:ℝ≥0):ℝ) from ht)).aestronglyMeasurable.restrict]
  have eq := start_pair μ (show 0 < ((T-s:ℝ≥0):ℝ) from ht)
    ((measurable_const (a:=(1:ℝ))).indicator hA) (bdd_ind A)
  simp only [K_ind hA] at eq
  simp only [probe,show (s:ℝ) < T from hs,ite_true,← NNReal.coe_sub hs.le]
  rw [← eq,← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx]

theorem transport (hw : GlobalLaw α c W) (μ : Iterate.Space) (hA : MeasurableSet A)
    (hr : r ≤ s) (hs : s ≤ T) :
    (heat (flow W μ (s-r)) (T-s)).real A = (heat μ (T-r)).real A -
      c * ∫ p, probe T A 0 (r+p.1) p.2 * W μ p.1 p.2 ^ α ∂strip ((s:ℝ)-r) := by
  rcases eq_or_lt_of_le hr with e|h
  · subst r; simp [flow,strip]
  have ht : 0 < ((s-r:ℝ≥0):ℝ) := tsub_pos_of_lt h
  have he : Measurable (probe T A 0 s) := (probe_meas T hA).comp
    ((measurable_const (a:=(s:ℝ))).prodMk measurable_id)
  have hs' : (s:ℝ) ≤ T := hs
  rw [heat_probe _ hA hs,heat_probe _ hA (hr.trans hs),flow,
    ite_eq_right (tsub_pos_of_lt h).ne',weak hw μ ht he (pb T hA s),NNReal.coe_sub hr] 
  have hd : (0:ℝ) < (s:ℝ)-r := sub_pos.mpr h
  simp_rw [contract hA hs' hd,sub_sub_cancel]
  congr 2
  apply integral_congr_ae
  filter_upwards [strip_pos ((s:ℝ)-r)] with p hp
  rw [contract hA hs' (sub_pos.mpr hp.2),show (s:ℝ)-(s-r-p.1) = (r:ℝ)+p.1 by ring]

theorem flow_le (hw : GlobalLaw α c W) (μ : Iterate.Space) (s : ℝ≥0) :
    mass (flow W μ s) ≤ mass μ := by
  rw [flow]
  split_ifs with h
  · exact le_rfl
  exact (hw.state μ s (show 0 < s from pos_of_ne_zero h)).2

theorem flow_density (hw : GlobalLaw α c W) (μ : Iterate.Space) (hs : 0 < s) :
    (flow W μ s).toMeasure = Paths.densityMeasure (fun x => (W μ s x).toNNReal) := by
  rw [flow,ite_eq_right hs.ne']
  exact (hw.state μ s hs).1

theorem flow_mass (hw : GlobalLaw α c W) (μ : Iterate.Space) (s : ℝ≥0) :
    mass (flow W μ s) = mass μ - c * ∫ p, W μ p.1 p.2 ^ α ∂strip s := by
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ s from bot_le) with e|h
  · subst s; simp [flow,strip]
  have hs : 0 < (s:ℝ) := h
  have eq (a : ℝ) (ha : 0 < a) (y : ℝ) : Kt (fun _ => 1) a y = 1 := by
    simp_rw [Kt,mul_one,heat_symm a _ y,integral_heatKernel_sub ha]
  have he := weak hw μ hs (measurable_const (a:=(1:ℝ))) (fun _ => le_rfl)
  simp only [integral_const,smul_eq_mul,mul_one,eq _ hs] at he
  rw [flow,ite_eq_right h.ne',mass,mass,he]
  congr 2
  apply integral_congr_ae
  filter_upwards [strip_pos s] with p hp
  rw [eq _ (sub_pos.mpr hp.2),one_mul]

end G04.Dual.ArcTest
