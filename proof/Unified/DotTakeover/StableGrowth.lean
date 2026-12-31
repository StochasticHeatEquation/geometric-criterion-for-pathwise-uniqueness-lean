import Unified.DotTakeover.NG.Four
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StableGrowth
open Unified.Theory09 Unified.NG
open _root_.Theory05.Walsh.Grid

def gate (d : ℝ) (x : Vec 3) := Real.smoothTransition (4*x 0/d-1)
def extension (d : ℝ) (φ : Vec 3 → ℝ) (x : Vec 3) := gate d x * φ x

theorem extension_smooth {φ : Vec 3 → ℝ} (h : ContDiffOn ℝ 2 φ positiveDomain)
    {d : ℝ} (hd : 0 < d) : ContDiff ℝ 2 (extension d φ) := by
  let q := fun x : Vec 3 => 4*x 0/d-1
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x 0
  · have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hc.comp hq).contDiffAt.mul (h.contDiffAt (positive_open.mem_nhds hx))
  · have hh : q x < 0 := sub_neg.mpr ((div_lt_iff₀ hd).mpr (by linarith))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(hq.continuous.tendsto x).eventually (gt_mem_nhds hh)] with z hz
    unfold extension gate
    exact (congrArg (fun a => a * φ z) (Real.smoothTransition.zero_of_nonpos hz.le)).trans (zero_mul _)

theorem extension_local {φ : Vec 3 → ℝ} {d : ℝ} (hd : 0 < d) {x : Vec 3}
    (hx : d ≤ x 0) : extension d φ =ᶠ[𝓝 x] φ := by
  let q := fun x : Vec 3 => 4*x 0/d-1
  have hq : Continuous q := by unfold q; fun_prop
  have hh : 1 < q x := by
    have hp : 2 < 4*x 0/d := (lt_div_iff₀ hd).mpr (by linarith)
    unfold q; linarith
  filter_upwards [(hq.tendsto x).eventually (lt_mem_nhds hh)] with z hz
  exact (congrArg (fun a => a * φ z) (Real.smoothTransition.one_of_one_le hz.le)).trans (one_mul _)

theorem gate_abs_le (d : ℝ) (x : Vec 3) : |gate d x| ≤ 1 := by
  unfold gate
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem gate_zero {d : ℝ} (hd : 0 < d) {x : Vec 3} (hx : x 0 ≤ 0) : gate d x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 4*x 0/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  linarith

theorem bellAt_abs (c h x y : ℝ) : |bellAt c h x y| ≤ 1 := by
  unfold bellAt bell
  rw [abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sqrt (c/h)*(y-x))])

theorem profile_le (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : FiniteMeasure ℝ) :
    |Gaussian.pair ρ (profile c h k x)| ≤ Gaussian.pair ρ (weight h k x) := by
  let w := weight h k x
  have hi := (Test.heat hh k x).integrable ρ
  have h := norm_integral_le_of_norm_le hi (ae_of_all _ fun y => by
    change ‖profile c h k x y‖ ≤ w y
    rw [profile,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg hh k x y)]
    exact mul_le_of_le_one_right (weight_nonneg hh k x y) (bellAt_abs c h x y))
  simpa only [Gaussian.pair,Real.norm_eq_abs,w] using h

theorem square_weighted_bound {h : ℝ} (hh : 0 < h) (k x : ℝ) {K : ℝ → ℝ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hK : ∀ y z, |K y z| ≤ L) (ρ : FiniteMeasure ℝ) :
    |squarePair (weightedKernel h k x K) ρ| ≤
      L*(Gaussian.pair ρ (weight h k x))^2 := by
  let w := weight h k x
  have hi := (Test.heat hh k x).integrable ρ
  have hj := (hi.mul_prod hi).const_mul L
  have he := norm_integral_le_of_norm_le hj (ae_of_all _ fun p : ℝ × ℝ => by
    change ‖weightedKernel h k x K p.1 p.2‖ ≤ L*(w p.1*w p.2)
    rw [weightedKernel,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (weight_nonneg hh k x _),abs_of_nonneg (weight_nonneg hh k x _)]
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (weight_nonneg hh k x _) (weight_nonneg hh k x _)))
  rw [integral_const_mul,integral_prod_mul] at he
  simpa [squarePair,Gaussian.pair,w,Real.norm_eq_abs,pow_two] using he

theorem primitive_abs {B : ℝ → ℝ} {M z : ℝ} (hM : 0 ≤ M) (hz : 0 < z)
    (hb : ∀ w, 0 < w → |B w| ≤ M) :
    |∫ w in 0..z, B w| ≤ M*z := by
  rw [intervalIntegral.integral_of_le hz.le,← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0:ℝ) z))
    (f := B) (C := M) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      rw [Real.norm_eq_abs]
      exact hb w hw.1)
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hz.le] at hh
  exact hh

theorem four_growth {B : ℝ → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ w, 0 < w → |B w| ≤ M) {v : Vec 3}
    (hz : 0 < v 0) (hl : |v 1| ≤ v 0) (hq : |v 2| ≤ L*(v 0)^2) (i : Fin 4) :
    |four B i v| ≤ M*(1+L)*v 0 := by
  fin_cases i
  · change |v 0 * B (v 0)| ≤ _
    rw [abs_mul,abs_of_nonneg hz.le]
    nlinarith [mul_le_mul_of_nonneg_left (hb _ hz) hz.le,
      mul_nonneg (mul_nonneg hM hL) hz.le]
  · change |B (v 0)*v 1| ≤ _
    rw [abs_mul]
    have he := mul_le_mul (hb _ hz) hl (abs_nonneg _) hM
    nlinarith [mul_nonneg (mul_nonneg hM hL) hz.le]
  · change |B (v 0)*v 2/v 0| ≤ _
    rw [abs_div,abs_mul,abs_of_nonneg hz.le,div_le_iff₀ hz]
    have he := mul_le_mul (hb _ hz) hq (abs_nonneg _) hM
    calc
      |B (v 0)| * |v 2| ≤ M*(L*(v 0)^2) := he
      _ ≤ M*(1+L)*v 0*v 0 := by nlinarith [mul_nonneg hM (sq_nonneg (v 0))]
  · change |∫ w in 0..v 0, B w| ≤ _
    exact (primitive_abs hM hz hb).trans (by nlinarith [mul_nonneg (mul_nonneg hM hL) hz.le])

theorem extension_four_growth {B : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ w, 0 < w → |B w| ≤ M) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (k x : ℝ) {K : ℝ → ℝ → ℝ} (hK : SmoothSum K) {d : ℝ} (hd : 0 < d)
    (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : FiniteMeasure ℝ,
      |extension d (four B i) (readThree (weight h k x) (profile c h k x)
          (weightedKernel h k x K) ρ)| ≤ C*(1+(ρ.mass:ℝ)) := by
  obtain ⟨L,hL⟩ := hK.bounded
  have hLn : 0 ≤ L := (abs_nonneg _).trans (hL 0 0)
  obtain ⟨hs,E,hE,hEb⟩ := Test.heat hh k x
  refine ⟨M*(1+L)*E,by positivity,fun ρ => ?_⟩
  let v := readThree (weight h k x) (profile c h k x) (weightedKernel h k x K) ρ
  have hv : v 0 = Gaussian.pair ρ (weight h k x) := rfl
  have hz : 0 ≤ v 0 := integral_nonneg (weight_nonneg hh k x)
  by_cases hp : 0 < v 0
  · have hq : |v 2| ≤ L*(v 0)^2 := square_weighted_bound hh k x hLn hL ρ
    have hl : |v 1| ≤ v 0 := profile_le c hh k x ρ
    have he : v 0 ≤ E*(ρ.mass:ℝ) := by
      rw [← abs_of_nonneg hz,← Real.norm_eq_abs,hv]
      exact Clock.pairing_bound (fun y => by simpa only [Real.norm_eq_abs] using (hEb y).1) _
    change |extension d (four B i) v| ≤ _
    rw [extension,abs_mul]
    calc
      |gate d v| * |four B i v| ≤ |four B i v| := mul_le_of_le_one_left (abs_nonneg _) (gate_abs_le d v)
      _ ≤ M*(1+L)*v 0 := four_growth hM hLn hb hp hl hq i
      _ ≤ M*(1+L)*E*(1+(ρ.mass:ℝ)) := by
        have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ M*(1+L))
        nlinarith [show 0 ≤ M*(1+L)*E by positivity]
  · change |extension d (four B i) v| ≤ _
    rw [extension,gate_zero hd (le_of_not_gt hp),zero_mul,abs_zero]
    positivity

#print axioms extension_smooth
#print axioms extension_local
#print axioms profile_le
#print axioms square_weighted_bound
#print axioms four_growth
#print axioms extension_four_growth
end Unified.DotTakeover.StableGrowth
