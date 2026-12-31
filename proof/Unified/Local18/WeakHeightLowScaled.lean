import Unified.Local18.WeakHeightLowUnit
import ComparisonInputs

/-! The actual transition law with physical duration (400+r)h is pushed
to the very same unit kernel at time one. No fresh kernel is introduced. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical

local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ C k H : ℝ}

def capRead (k D H : ℝ) (η : FM) : ℝ :=
  {ν : FM | (readProfile ν 0 : ℝ) ≤ D^(-k)*H}.indicator (fun _ => (1:ℝ)) η

theorem capRead_meas (k D H : ℝ) : Measurable (capRead k D H) :=
  measurable_const.indicator (measurableSet_le
    (profile_joint.comp (measurable_id.prodMk measurable_const)) measurable_const)

theorem capRead_range (k D H : ℝ) (η : FM) :
    0 ≤ capRead k D H η ∧ capRead k D H η ≤ 1 := by
  by_cases e : (readProfile η 0 : ℝ) ≤ D^(-k)*H <;> simp [capRead,e]

theorem focus_unit_heat (ν : FM) {h D : ℝ} (hh : 0 < h) (hd : 0 < D) (k x y : ℝ) :
    HeatStart.evolve (focus (h*D) k (x+Real.sqrt h*y) ν) 1 0 =
      D^(-k) * (∫ z, heatKernel D (y-z) ∂(zoomState ν h k x : Measure ℝ)) := by
  have e := heatZoom ν (mul_pos hh hd) (show 0 < (1:ℝ) by norm_num) k (x+Real.sqrt h*y) 0
  have e' := heatZoom ν hh hd k x y
  change HeatStart.evolve (focus (h*D) k (x+Real.sqrt h*y) ν) 1 0 =
    (h*D)^(-k)*HeatStart.evolve ν (h*D*1) ((x+Real.sqrt h*y)+Real.sqrt (h*D)*0) at e
  rw [mul_one,mul_zero,add_zero] at e
  change (∫ z, heatKernel D (y-z) ∂(zoomState ν h k x : Measure ℝ)) =
    h^(-k)*HeatStart.evolve ν (h*D) (x+Real.sqrt h*y) at e'
  rw [e,e',Real.mul_rpow hh.le hd.le]
  ring

theorem actual_window_cap (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hc : 0 ≤ C) (hH : 0 ≤ H)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ν : FM) (h D x y : ℝ), 0 < h → D ∈ Icc (400:ℝ) 401 →
      (∫ η, capRead (powerIndex α γ) D H
        (focus (h*D) (powerIndex α γ) (x+Real.sqrt h*y) η) ∂K (h*D).toNNReal ν) ≤
      A*(1+(∫ z, heatKernel D (y-z) ∂(zoomState ν h (powerIndex α γ) x : Measure ℝ)))^(-10*α) := by
  let k := powerIndex α γ
  have hk : 0 ≤ k := le_trans (by norm_num) (power_half actual)
  obtain ⟨A,hA,bd⟩ := actual_unit_cap actual ha hg hg' hk hc hH bands
  refine ⟨A,hA,?_⟩
  intro ν h D x y hh hd
  have pD : 0 < D := by linarith [hd.1]
  let d := h*D
  have pd : 0 < d := mul_pos hh pD
  let c := x+Real.sqrt h*y
  let m := ∫ z, heatKernel D (y-z) ∂(zoomState ν h k x : Measure ℝ)
  have hm : 0 ≤ m := integral_nonneg fun _ => heatKernel_nonneg _ _
  have e := actual_scaling actual d d c pd pd.le le_rfl ν
  rw [div_self pd.ne',Real.toNNReal_one] at e
  change (∫ η, capRead k D H (focus d k c η) ∂K d.toNNReal ν) ≤ A*(1+m)^(-10*α)
  rw [← integral_map (focus_meas d k c).aemeasurable (capRead_meas k D H).aestronglyMeasurable,e]
  have mE : MeasurableSet {η : FM | (readProfile η 0 : ℝ) ≤ D^(-k)*H} :=
    measurableSet_le (profile_joint.comp (measurable_id.prodMk measurable_const)) measurable_const
  simp only [capRead]
  rw [integral_indicator mE,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  exact bd (focus d k c ν) m D hm hd (focus_unit_heat ν hh pD k x y)

end Unified.Local18
#print axioms Unified.Local18.actual_window_cap
