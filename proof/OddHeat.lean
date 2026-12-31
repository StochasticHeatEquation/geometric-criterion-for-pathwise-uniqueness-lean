import Replacement

/- Split at the perpendicular bisector. The reflected difference of
two heat kernels has constant sign on each half. Its positive part
loses exactly the smaller kernel, including for an atom on the cut. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {s r t k : ℝ}

theorem oddTail (hs : 0 < s) (ht : t ∈ Icc (64*s) (128*s)) (x y z : ℝ) :
    min (heatKernel t (x-z)) (heatKernel t (y-z)) ≤
      2 * Real.exp (-(1/2048 * (|x-y|^2/s))) * heatKernel (256*s) (x-z) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hr : 0 < 256*s := by positivity
  have pk : peak t ≤ 2*peak (256*s) := by
    unfold peak
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le]
  have aux (w : ℝ) (h : (x-z)^2/2 + (x-y)^2/8 ≤ (w-z)^2) :
      heatKernel t (w-z) ≤
        2 * Real.exp (-(1/2048 * (|x-y|^2/s))) * heatKernel (256*s) (x-z) := by
    have e : -((w-z)^2)/(2*t) ≤ -(1/2048 * (|x-y|^2/s)) + -((x-z)^2)/(2*(256*s)) := by
      rw [sq_abs]
      refine le_trans (b:= -((w-z)^2)/(2*(128*s))) ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg (w-z)) (sub_nonneg.mpr ht.2)]
      · field_simp
        linarith
    rw [heatKernel,ite_eq_left hp,heatKernel,ite_eq_left hr]
    refine (mul_le_mul pk (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
      (by unfold peak; positivity)).trans_eq ?_
    rw [Real.exp_add]
    unfold peak
    ring
  rcases le_total ((x-z)^2) ((y-z)^2) with h|h
  · exact min_le_of_right_le (aux y (by nlinarith [sq_nonneg (x+y-2*z)]))
  exact min_le_of_left_le (aux x (by nlinarith [sq_nonneg (x+y-2*z)]))

noncomputable def oddValue (t x y z : ℝ) :=
  max (heatKernel t (x-z) - heatKernel t (y-z)) 0

noncomputable def oddMean (μ : FiniteMeasure ℝ) (t x y : ℝ) :=
  ∫ z, oddValue t x y z ∂(μ : Measure ℝ)

theorem oddLoss (μ : FiniteMeasure ℝ) (hs : 0 < s) (ht : t ∈ Icc (64*s) (128*s)) (x y : ℝ) :
    HeatStart.evolve μ t x - oddMean μ t x y ≤
      2 * Real.exp (-(1/2048 * (|x-y|^2/s))) * HeatStart.evolve μ (256*s) x := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have ix := HeatStart.slice_integrable μ hp x
  have iy := HeatStart.slice_integrable μ hp y
  have j := HeatStart.slice_integrable μ (show 0 < 256*s by positivity) x
  have i : Integrable (oddValue t x y) (μ : Measure ℝ) := (ix.sub iy).sup (integrable_const 0)
  unfold HeatStart.evolve oddMean
  rw [← integral_sub ix i,← integral_const_mul]
  refine integral_mono (ix.sub i) (j.const_mul _) fun z => ?_
  refine le_trans (b:=min (heatKernel t (x-z)) (heatKernel t (y-z))) ?_ (oddTail hs ht x y z)
  change heatKernel t (x-z) - max (heatKernel t (x-z) - heatKernel t (y-z)) 0 ≤ _
  exact le_min (sub_le_self _ (le_max_right _ _)) (sub_le_comm.mpr (le_max_left _ _))

theorem oddScale (μ : FiniteMeasure ℝ) (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (hk : 0 ≤ k)
    (x y : ℝ) :
    2*(r^(-k)*HeatStart.evolve μ (s+127*r) x - r^(-k)*oddMean μ (s+127*r) x y) ≤
      (4*2^k)*Real.exp (-(1/2048 * (|x-y|^2/s))) * heatMoment (focus s k x μ) 256 := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have h : s+127*r ∈ Icc (64*s) (128*s) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have b : r^(-k) ≤ 2^k * s^(-k) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr.1 (neg_nonpos.mpr hk)).trans_eq ?_
    rw [Real.div_rpow hs.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  rw [← mul_sub,focus,rawZoomMean μ k x hs (by norm_num),mul_comm s (256:ℝ)]
  have p := mul_le_mul_of_nonneg_left (oddLoss μ hs h x y) (by positivity : 0 ≤ r^(-k))
  have j := HeatStart.nonneg μ (256*s) x
  refine (mul_le_mul_of_nonneg_left (p.trans (mul_le_mul_of_nonneg_right b (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end CriticalGeometry
