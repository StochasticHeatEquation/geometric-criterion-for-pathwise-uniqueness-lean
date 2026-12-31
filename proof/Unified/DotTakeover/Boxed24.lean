import Unified.Local18.ShapeBox

/- boxed-heat-means-proof -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified.HeatStart Unified.Local18
namespace SHEUnified.Group24.Boxed
set_option maxHeartbeats 800000

def low (L : ℝ) := Real.exp (-2*(1+radius (24*L^2))^2)
def crest (v : ℝ) := (Real.sqrt (2*Real.pi*v))⁻¹
def high := crest (1/4)*Real.exp 1/crest 128

theorem crest_anti {v t : ℝ} (hv : 0 < v) (h : v ≤ t) : crest t ≤ crest v :=
  inv_anti₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi*v))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity)))

variable {L v y : ℝ}

theorem lower_kernel (hv : v ∈ Icc (1/4:ℝ) (1/2)) (hy : |y| ≤ 1/4)
    {z : ℝ} (hz : z ∈ coreWindow L) :
    low L * heatKernel 1 z ≤ heatKernel v (y-z) := by
  let R := radius (24*L^2)
  have hp : 0 < v := by linarith [hv.1]
  have hd : |y-z| ≤ 1+R :=
    (abs_sub _ _).trans (add_le_add (hy.trans (by norm_num)) (abs_le.mpr hz))
  have hu : (y-z)^2 ≤ (1+R)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hq : -2*(1+R)^2 ≤ -((y-z)^2)/(2*v) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hu,mul_nonneg (sq_nonneg (1+R)) (sub_nonneg.mpr hv.1)]
  have ha : heatKernel 1 z ≤ crest v := by
    refine (heatKernel_le_at_zero zero_lt_one _).trans ?_
    simpa [heatKernel,crest] using (crest_anti hp (show v ≤ 1 by linarith [hv.2]))
  rw [heatKernel,if_pos zero_lt_one] at ha
  rw [heatKernel,if_pos zero_lt_one,heatKernel,if_pos hp,mul_comm (low L)]
  exact mul_le_mul ha (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le (by positivity)

theorem upper_kernel (hv : v ∈ Icc (1/4:ℝ) (1/2)) (hy : |y| ≤ 1/4) (z : ℝ) :
    heatKernel v (y-z) ≤ high * heatKernel 128 z := by
  have hp : 0 < v := by linarith [hv.1]
  have hy2 : y^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hq : -((y-z)^2)/(2*v) ≤ 1 + -(z^2)/(2*128) := by
    refine le_trans (b := -((y-z)^2)) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (sq_nonneg (y-z)) (sub_nonneg.mpr hv.2)]
    · nlinarith only [hy2,sq_nonneg (z-2*y),sq_nonneg z]
  rw [heatKernel,if_pos hp,heatKernel,if_pos (by norm_num : (0:ℝ) < 128)]
  refine (mul_le_mul (crest_anti (by norm_num) hv.1) (Real.exp_le_exp.mpr hq)
    (Real.exp_pos _).le (by unfold crest; positivity)).trans_eq ?_
  change crest (1/4) * _ = high * (crest 128 * _)
  rw [Real.exp_add]
  have hp' : 0 < crest 128 := by unfold crest; positivity
  unfold high
  field_simp

theorem boxed_heat_means (hL : 0 < L) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ g : FiniteMeasure ℝ, g ∈ box L →
      ∀ v ∈ Icc (1/4:ℝ) (1/2), ∀ y : ℝ, |y| ≤ 1/4 →
        c ≤ evolve g v y ∧ evolve g v y ≤ C := by
  let c := low L * (L⁻¹/2)
  have hl : 0 < low L := Real.exp_pos _
  have hh : 0 < high := by unfold high crest; positivity
  refine ⟨c,max c (high*L),mul_pos hl (by positivity),le_max_left _ _,?_⟩
  intro g hg v hv y hy
  have hp : 0 < v := by linarith [hv.1]
  let η := g.restrict (coreWindow L)
  have he : ∀ᵐ z ∂η.toMeasure, z ∈ coreWindow L :=
    ae_restrict_mem (show MeasurableSet (coreWindow L) from measurableSet_Icc)
  constructor
  · refine (mul_le_mul_of_nonneg_left (core_mean hL hg) hl.le).trans ?_
    refine le_trans ?_ (Unified.HeatStart.mono (μ := η) (ν := g) Measure.restrict_le_self hp y)
    change low L * (∫ z, heatKernel 1 z ∂η.toMeasure) ≤ _
    rw [← integral_const_mul]
    exact integral_mono_ae ((kernel_integrable η zero_lt_one).const_mul _)
      (slice_integrable η hp y) (he.mono fun _ hz => lower_kernel hv hy hz)
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg.2 hh.le)
    change _ ≤ high * (∫ z, heatKernel 128 z ∂g.toMeasure)
    rw [← integral_const_mul]
    exact integral_mono (slice_integrable g hp y)
      ((kernel_integrable g (by norm_num : (0:ℝ) < 128)).const_mul _) (upper_kernel hv hy)

end SHEUnified.Group24.Boxed
end
