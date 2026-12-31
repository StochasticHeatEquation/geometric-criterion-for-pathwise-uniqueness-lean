import Unified.Local17.PhysicalKernel
import Unified.Local17.ZoomInterpolation

/-! Centered heat read of the physical transition. Its only law input is
at time 1-b with residual heat lag 128 b, including singular starts. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {b k : ℝ} {K : Law}

theorem centered (ν : FM) (t : ℝ) : HeatStart.evolve ν t 0 = moment ν t := by
  simp only [HeatStart.evolve, zero_sub, heatKernel_neg, moment]

theorem focus_moment (hb : 0 < b) (ν : FM) (k : ℝ) :
    moment (focus b k 0 ν) 128 = b ^ (-k) * moment ν (b*128) := by
  have ht : 0 < b*128 := by positivity
  have h128 : (0:ℝ) < 128 := by norm_num
  have scale (x : ℝ) : heatKernel 128 ((x-0)/Real.sqrt b) =
      Real.sqrt b * heatKernel (b*128) x := by
    rw [sub_zero, heatKernel, ite_eq_left h128, heatKernel, ite_eq_left ht, div_pow,
      Real.sq_sqrt hb.le, show 2*Real.pi*(b*128) = b*(2*Real.pi*128) by ring,
      Real.sqrt_mul hb.le, mul_inv_rev,
      show -(x^2/b)/(2*128) = -x^2/(2*(b*128)) by ring]
    have hs := (Real.sqrt_pos.mpr hb).ne'
    field_simp
  change (∫ z, heatKernel 128 z ∂(ENNReal.ofReal (b ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-0)/Real.sqrt b))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (continuous_heatKernel h128).aestronglyMeasurable]
  simp_rw [scale, integral_const_mul]
  rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hb, sub_add_cancel]
  rfl

def heatRead (K : Law) (b : ℝ) (μ : FM) : Prop :=
  K (1-b).toNNReal μ univ = 1 ∧
  Integrable (fun ν => moment ν (b*128)) (K (1-b).toNNReal μ) ∧
  (∫ ν, moment ν (b*128) ∂K (1-b).toNNReal μ) = moment μ (1+127*b)

theorem restore_Y : restoreZero 0 Y = fun ν => moment ν 128 := by
  funext ν
  by_cases h : ν = 0
  · rw [h, restoreZero_zero, moment_zero]
  · exact restoreZero_val Y ⟨ν,h⟩

theorem act_Y (hb : 0 < b) (μ : State) (law : heatRead K b μ.val) (k : ℝ) :
    Integrable Y (transition K k b μ) ∧
    act (transition K k b) Y μ = b ^ (-k) * moment μ.val (1+127*b) := by
  have m := moment_meas (by norm_num : (0:ℝ) < 128)
  have i : Integrable (fun ν => moment ν 128)
      ((K (1-b).toNNReal μ.val).map (focus b k 0)) := by
    apply (integrable_map_measure m.aestronglyMeasurable (focus_meas _ _ _).aemeasurable).mpr
    simp only [Function.comp_def, focus_moment hb]
    exact law.2.1.const_mul _
  constructor
  · have j : Integrable (fun ν => moment ν 128)
        ((transition K k b μ).map Subtype.val) := by
      rw [killed K k b μ]
      exact i.restrict
    exact (integrable_map_measure m.aestronglyMeasurable measurable_subtypeVal.aemeasurable).mp j
  · rw [← read_act my, restore_Y, readQ]
    simp_rw [focus_moment hb, integral_const_mul, law.2.2]

theorem act_bound (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ) (k : ℝ) :
    (∀ μ, transition K k b μ univ ≤ 1) ∧ (∀ μ, Integrable Y (transition K k b μ)) ∧
    ∀ μ, act (transition K k b) Y μ ≤
      (b ^ (-k) * price b) * Z μ ^ (1-exponent b) * Y μ ^ exponent b := by
  refine ⟨subprob (fun μ => (law μ.val).1) k,
    fun μ => (act_Y hb.1 μ (law μ.val) k).1, fun μ => ?_⟩
  rw [(act_Y hb.1 μ (law μ.val) k).2, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (moment_interpolate hb μ.val)
    (Real.rpow_nonneg hb.1.le _)

theorem zero_ae (hb : 0 < b) (law : heatRead K b 0) :
    ∀ᵐ ν ∂K (1-b).toNNReal 0, ν = 0 := by
  have e := law.2.2
  rw [moment_zero] at e
  have h := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun ν => moment ν (b*128)) from fun ν =>
      integral_nonneg fun _ => heatKernel_nonneg _ _) law.2.1).mp e
  filter_upwards [h] with ν hν
  by_contra ne
  exact (moment_pos ⟨ν,ne⟩ (show 0 < b*128 by positivity)).ne hν.symm

theorem unit_eigen {f : State → ℝ} {r : ℝ} (hb : 0 < b) (law : heatRead K b 0)
    (mf : Measurable f) (eig : ∀ μ, act (transition K k b) f μ = r * f μ) (μ : FM) :
    readQ K focus k b (restoreZero 0 f) μ = r * restoreZero 0 f μ := by
  by_cases h : μ = 0
  · rw [h, readQ, restoreZero_zero, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [zero_ae hb law] with ν e
    simp [e]
  · let x : State := ⟨μ,h⟩
    change readQ K focus k b (restoreZero 0 f) x.val = r * restoreZero 0 f x.val
    rw [read_act mf, restoreZero_val, eig]

end Unified.Local17.Physical
