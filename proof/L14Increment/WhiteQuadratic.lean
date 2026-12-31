import L14Increment.WhiteSteps
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteSteps
open SHEClosed.Actual SHEClosed.Actual.Driven
open Unified.Mild Tight Local17.Physical PathSpace SHEClosed.Actual.Limit
set_option maxHeartbeats 2000000

theorem exp_third (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - 1 - x - x^2/2‖ ≤ ‖x‖^3 := by
  have h := Complex.exp_bound hx (n:=3) (by decide)
  have e : Complex.exp x - (∑ m ∈ Finset.range 3, x^m / m.factorial) =
      Complex.exp x - 1 - x - x^2/2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [e] at h
  refine h.trans ?_
  calc
    _ ≤ ‖x‖^3 * 1 := by gcongr; norm_num [Nat.factorial]
    _ = _ := mul_one _

theorem symbol_error (a : Stable.Index) (d t : ℝ) (n : ℕ)
    (hn : |d*t| ≤ (n+2:ℕ)) :
    ‖symbol a d t n - (-((d*t:ℝ):ℂ)^2)‖ ≤ 2*|d*t|^3/(n+2:ℕ) := by
  let k := n+2
  have hk : 1 < k := by dsimp [k];omega
  let J := Band.white a hk
  let b := d*t
  let y (z : ℝ) : ℂ := ((b * J.layer.tag z : ℝ):ℂ)*Complex.I
  let f (z : ℝ) := Complex.exp (y z) - 1 - y z
  let g (z : ℝ) : ℝ := (b * J.layer.tag z)^2/2
  let R (z : ℝ) := f z + (g z:ℂ)
  let H (z : ℝ) := |b|^3/(k:ℝ) * J.layer.tag z^2
  have hm : Measurable (fun z => (J.layer.tag z)^2) := J.layer.borel.pow_const 2
  have h2 : Integrable (fun z => (J.layer.tag z)^2) J.measure := by
    refine (integrable_const (μ:=J.measure) ((k:ℝ)^2)).mono_nonneg hm.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    exact pow_le_pow_left₀ (J.layer.limits z hz).1 (J.layer.limits z hz).2 _
  have hg : Integrable g J.measure := by
    unfold g
    simp only [mul_pow]
    exact (h2.const_mul _).div_const _
  have hH : Integrable H J.measure := h2.const_mul _
  have hR : ∀ᵐ z ∂J.measure, ‖R z‖ ≤ H z := by
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    have pk : 1 < (k:ℝ) := by exact_mod_cast hk
    have hz0 : 0 ≤ J.layer.tag z := (J.layer.limits z hz).1
    have hzk : J.layer.tag z ≤ 1/(k:ℝ) :=
      (whiteMark_bounds pk (Band.coord_band a (Band.lo_pos a hk) (whiteScale_pos pk) hz)).2
    have hy : ‖y z‖ = |b| * J.layer.tag z := by
      simp [y,Complex.norm_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz0]
    have hy1 : ‖y z‖ ≤ 1 := by
      rw [hy]
      calc
        _ ≤ |b| * (1/(k:ℝ)) := mul_le_mul_of_nonneg_left hzk (abs_nonneg _)
        _ ≤ (k:ℝ) * (1/(k:ℝ)) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = 1 := by field_simp
    have eq : R z = Complex.exp (y z) - 1 - y z - (y z)^2/2 := by
      unfold R f g y
      push_cast
      simp only [mul_pow,Complex.I_sq]
      ring
    rw [eq]
    refine (exp_third (y z) hy1).trans ?_
    rw [hy,mul_pow]
    unfold H
    have h3 : J.layer.tag z^3 ≤ J.layer.tag z^2*(1/(k:ℝ)) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hzk (sq_nonneg _)
    calc
      _ ≤ |b|^3*(J.layer.tag z^2*(1/(k:ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have mt : Measurable J.layer.tag := J.layer.borel
  have my : Measurable y := by unfold y; fun_prop
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have mR : Measurable R := by unfold R; fun_prop
  have iR : Integrable R J.measure := hH.mono' mR.aestronglyMeasurable hR
  have iF : Integrable f J.measure := by
    have e : (fun z => R z - (g z:ℂ)) = f := by funext z; simp [R]
    rw [← e]
    exact iR.sub hg.ofReal
  have eg : (∫ z, g z ∂J.measure) = b^2 := by
    unfold g
    simp only [mul_pow,integral_div,integral_const_mul]
    rw [show (∫ z, J.layer.tag z^2 ∂J.measure) = 2 from Band.white_second a hk]
    ring
  have e : (∫ z, R z ∂J.measure) = symbol a d t n - (-((d*t:ℝ):ℂ)^2) := by
    calc
      _ = (∫ z, f z ∂J.measure) + (∫ z, (g z:ℂ) ∂J.measure) := integral_add iF hg.ofReal
      _ = _ := by
        rw [integral_complex_ofReal,eg]
        change symbol a d t n + ((b^2:ℝ):ℂ) = _
        dsimp only [b]
        push_cast
        ring
  rw [← e]
  refine (norm_integral_le_of_norm_le hH hR).trans_eq ?_
  unfold H
  rw [integral_const_mul,show (∫ z, J.layer.tag z^2 ∂J.measure) = 2 from Band.white_second a hk]
  dsimp [k,b]
  ring

theorem quadratic (a : Stable.Index) : Quadratic a := by
  intro d t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have tk : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h : Tendsto (fun n : ℕ => 2*|d*t|^3/((n+2:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tk
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [tk.eventually_ge_atTop |d*t|] with n hn
    exact symbol_error a d t n hn

theorem auxiliary_quadratic : Quadratic auxiliaryIndex := quadratic auxiliaryIndex

#print axioms exp_third
#print axioms symbol_error
#print axioms quadratic
#print axioms auxiliary_quadratic
end SHEUnified.L14Increment.WhiteSteps

