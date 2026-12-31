import Unified.DotTakeover.OccupationHeat
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

/-- Pointwise Gaussian comparison at double lag. The weaker explicit
constant 64 gives the same original C_M u^M tail, without altering
the theorem parameter range or the window radius. -/
theorem kernel_tail {d q D z : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hq : 0 ≤ q) (hz : q^2 ≤ z^2) :
    heatKernel d z ≤ (2*Real.exp (-(q^2)/(4*D)))*heatKernel (2*d) z := by
  have hd2 : 0 < 2*d := by positivity
  have hDp : 0 < D := hd.trans_le hD
  have he : -(z^2)/(4*d) ≤ -(q^2)/(4*D) := by
    rw [neg_div,neg_div]
    apply neg_le_neg
    calc
      _ ≤ q^2/(4*d) := div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hz (by positivity)
  have hnorm : Real.sqrt (2*Real.pi*(2*d)) = Real.sqrt 2*Real.sqrt (2*Real.pi*d) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1; ring
  have hp : 0 < Real.sqrt (2*Real.pi*d) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt 2 ≤ (2:ℝ) := (Real.sqrt_le_iff).mpr (by norm_num)
  have hk : heatKernel d z = (Real.sqrt 2*Real.exp (-(z^2)/(4*d)))*heatKernel (2*d) z := by
    rw [heatKernel,if_pos hd,heatKernel,if_pos hd2,hnorm,mul_inv,show -(z^2)/(2*(2*d)) = -(z^2)/(4*d) by ring]
    rw [show -(z^2)/(2*d) = -(z^2)/(4*d)+ (-(z^2)/(4*d)) by ring,Real.exp_add]
    field_simp
    <;> ring
  rw [hk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hs (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by norm_num)) (heatKernel_nonneg _ _)

theorem heatObs_tail (ν : FM) (x : ℝ) {q d D : ℝ} (hq : 0 < q) (hd : 0 < d) (hD : d ≤ D) :
    heatObs (restr ν (Metric.ball x (2*q))ᶜ) d (Metric.ball x q) ≤
      (2*Real.exp (-(q^2)/(4*D)))*obs ν univ := by
  let νo := restr ν (Metric.ball x (2*q))ᶜ
  let A := Metric.ball x q
  let C := 2*Real.exp (-(q^2)/(4*D))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd2 : 0 < 2*d := by positivity
  have hp (z : ℝ) (hz : z∈A) : HeatStart.evolve νo d z ≤ C*HeatStart.evolve νo (2*d) z := by
    have hzy : |z-x| < q := by simpa [A,Metric.mem_ball,Real.dist_eq] using hz
    unfold HeatStart.evolve
    rw [← integral_const_mul]
    apply integral_mono_ae (HeatStart.slice_integrable νo hd z) ((HeatStart.slice_integrable νo hd2 z).const_mul C)
    change ∀ᵐ y ∂ν.toMeasure.restrict (Metric.ball x (2*q))ᶜ, _
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl : MeasurableSet (Metric.ball x (2*q))ᶜ)] with y hy
    have hyx : 2*q ≤ |y-x| := by simpa [Metric.mem_ball,Real.dist_eq] using hy
    have ht := abs_sub_le y z x
    have hdist : q ≤ |z-y| := by rw [abs_sub_comm y z] at ht; linarith
    have hs : q^2 ≤ (z-y)^2 := by nlinarith [sq_abs (z-y),mul_nonneg hq.le (sub_nonneg.mpr hdist)]
    exact kernel_tail hd hD hq.le hs
  change (∫ z in A, HeatStart.evolve νo d z) ≤ C*obs ν univ
  have hstep : (∫ z in A, HeatStart.evolve νo d z) ≤ ∫ z in A, C*HeatStart.evolve νo (2*d) z :=
    setIntegral_mono_on (HeatStart.integrable νo hd).integrableOn ((HeatStart.integrable νo hd2).const_mul C).integrableOn measurableSet_ball hp
  calc
    _ ≤ ∫ z in A, C*HeatStart.evolve νo (2*d) z := hstep
    _ ≤ ∫ z, C*HeatStart.evolve νo (2*d) z := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun z => mul_nonneg hC (HeatStart.nonneg _ _ _)) ((HeatStart.integrable νo hd2).const_mul C)
    _ = C*obs νo univ := by rw [integral_const_mul,HeatStart.mass νo hd2]; rfl
    _ ≤ C*obs ν univ := mul_le_mul_of_nonneg_left
      (obs_mono ν νo Measure.restrict_le_self univ) hC

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.kernel_tail
#print axioms Unified.DotTakeover.Occupation.heatObs_tail

