import Unified.FlowMeasurable

/-! Localized ancestor sum, V8. Comparison of the two physical heat windows.
The constants are independent of the grid and of the two finite measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

abbrev State := FiniteMeasure ℝ

def centers (d : ℝ) := Icc (-d) d
def window (μ : State) (s B : ℝ) := {x | HeatStart.evolve μ s x ≤ B}

def distortion (D L : ℝ) := Real.sqrt D * Real.exp ((L + 1)^2)
def threshold (D L C k : ℝ) := distortion D L * C * D^k
def spread (D L : ℝ) := L * Real.sqrt D

theorem meas_window (μ : State) (s B : ℝ) : MeasurableSet (window μ s B) := by
  have mh : Measurable (fun x => HeatStart.evolve μ s x) :=
    Absorption.joint_heat.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact measurableSet_le mh measurable_const

variable {D T h L x y z u : ℝ}

theorem kernel_move (hh : 0 < h) (ht : 0 < T) (hd : 0 < D)
    (htd : 2*T ≤ h) (hl : h ≤ D*T) (hx : |x-y| ≤ (L+1)*Real.sqrt h) (w : ℝ) :
    heatKernel T (x-w) ≤ distortion D L * heatKernel h (y-w) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hh.le] at hsq
  have ha : (y-w)^2 ≤ 2*(x-w)^2 + 2*((L+1)^2*h) := by
    nlinarith only [hsq, sq_nonneg ((x-w)+(x-y))]
  have hb : (x-w)^2/h ≤ (x-w)^2/(2*T) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) htd
  have hc : (y-w)^2/(2*h) ≤ (x-w)^2/h + (L+1)^2 := by
    field_simp
    linarith
  have he : -((x-w)^2)/(2*T) ≤ (L+1)^2 + -((y-w)^2)/(2*h) := by
    rw [neg_div, neg_div]
    linarith only [hb,hc]
  have hs : Real.sqrt (2*Real.pi*h) ≤ Real.sqrt D * Real.sqrt (2*Real.pi*T) := by
    rw [← Real.sqrt_mul hd.le]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)]
  have hp : (Real.sqrt (2*Real.pi*T))⁻¹ ≤ Real.sqrt D * (Real.sqrt (2*Real.pi*h))⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hs)
  rw [heatKernel, ite_eq_left ht, heatKernel, ite_eq_left hh]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [Real.exp_add, distortion]
  ring

theorem window_move (μ : State) {C k : ℝ}
    (hh : 0 < h) (hu : 0 < u) (he : h = D*u)
    (ht : 1 ≤ T) (hd : 2*T ≤ D)
    (hx : |x-y| ≤ (L+1)*Real.sqrt h) (hy : y ∈ window μ h (C*h^k)) :
    x ∈ window μ (T*u) (threshold D L C k * u^k) := by
  have dp : 0 < D := by linarith
  have tu : 0 < T*u := mul_pos (by linarith) hu
  have hm : 2*(T*u) ≤ h := by rw [he, ← mul_assoc]; gcongr
  have hl : h ≤ D*(T*u) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le ht) dp.le
  have bound : HeatStart.evolve μ (T*u) x ≤ distortion D L * HeatStart.evolve μ h y := by
    unfold HeatStart.evolve
    rw [← integral_const_mul]
    exact integral_mono (HeatStart.slice_integrable μ tu x)
      ((HeatStart.slice_integrable μ hh y).const_mul _)
      (fun w => kernel_move hh tu dp hm hl hx w)
  change HeatStart.evolve μ h y ≤ C*h^k at hy
  refine bound.trans ((mul_le_mul_of_nonneg_left hy (show 0 ≤ distortion D L by
    unfold distortion; positivity)).trans_eq ?_)
  rw [he, Real.mul_rpow dp.le hu.le,threshold]
  ring

/-- The slice of admissible centers for a single particle z. -/
def fiber (μ : State) (d r s B z : ℝ) :=
  centers d ∩ (window μ s B ∩ Metric.ball z r)

theorem fiber_meas (μ : State) (d r s B z : ℝ) : MeasurableSet (fiber μ d r s B z) :=
  measurableSet_Icc.inter ((meas_window μ s B).inter measurableSet_ball)

theorem length_move (μ : State) {C k : ℝ}
    (hh : 0 < h) (hu : 0 < u) (he : h = D*u)
    (ht : 1 ≤ T) (hd : 2*T ≤ D) (hl : 0 < L)
    (hs : (L+1)*Real.sqrt h ≤ 1) (z : ℝ) :
    volume.real (fiber μ 1 (L*Real.sqrt h) h (C*h^k) z) ≤
      spread D L * volume.real (fiber μ 2 (Real.sqrt u) (T*u) (threshold D L C k * u^k) z) := by
  have dp : 0 < D := by linarith
  have hu' : Real.sqrt u ≤ Real.sqrt h := by
    rw [he]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hu.le (by linarith))
  by_cases hne : (fiber μ 1 (L*Real.sqrt h) h (C*h^k) z).Nonempty
  · obtain ⟨y,hy,hwin,hyz⟩ := hne
    have inc : Metric.ball z (Real.sqrt u) ⊆
        fiber μ 2 (Real.sqrt u) (T*u) (threshold D L C k * u^k) z := by
      intro x hx
      have hxy : |x-y| ≤ (L+1)*Real.sqrt h := by
        rw [← Real.dist_eq]
        refine (dist_triangle x z y).trans ?_
        rw [dist_comm z y]
        linarith only [(Metric.mem_ball.mp hx), (Metric.mem_ball.mp hyz), hu']
      have hb := abs_le.mp (hxy.trans hs)
      refine ⟨⟨by linarith only [hy.1,hb.1], by linarith only [hy.2,hb.2]⟩,
        window_move μ hh hu he ht hd hxy hwin,hx⟩
    have small : fiber μ 1 (L*Real.sqrt h) h (C*h^k) z ⊆ Metric.ball z (L*Real.sqrt h) :=
      fun _ ha => ha.2.2
    refine (measureReal_mono (μ:=volume) small).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (measureReal_mono inc
        (measure_ne_top_of_subset (show fiber μ 2 (Real.sqrt u) (T*u)
          (threshold D L C k * u^k) z ⊆ Icc (-2:ℝ) 2 from fun _ a => a.1)
          (measure_Icc_lt_top.ne))) (show 0 ≤ spread D L by unfold spread; positivity)))
    rw [Real.volume_real_ball (by positivity),Real.volume_real_ball (by positivity),
      he,Real.sqrt_mul dp.le,spread]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hne,measureReal_empty]
    exact mul_nonneg (by unfold spread; positivity) measureReal_nonneg

end Unified.DotTakeover.LocalizedAncestor
