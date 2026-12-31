import Actual.RawLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

theorem exp_third {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - 1 - x - x^2/2‖ ≤ ‖x‖^3 := by
  have h := Complex.exp_bound hx (n:=3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show Complex.exp x - 1 - x - x^2/2 = Complex.exp x - (1+x+x^2/2) by ring]
  exact h.trans (by nlinarith [show 0 ≤ ‖x‖^3 by positivity])

theorem exp_limit (z : ℂ) :
    Tendsto (fun k : ℕ => 2*(k:ℂ)^2*(Complex.exp (z/k) - 1 - z/k)) atTop (𝓝 (z^2)) := by
  have h : Tendsto (fun k : ℕ => (2*‖z‖^3)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖z‖)] with k hk hk'
  have he : ‖z/(k:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact hk'
  have hk₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show 2*(k:ℂ)^2*(Complex.exp (z/k) - 1 - z/k) - z^2 =
      2*(k:ℂ)^2*(Complex.exp (z/k) - 1 - z/k - (z/k)^2/2) by field_simp,
    norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_third he) (norm_nonneg _)) ?_
  rw [norm_mul,norm_pow,norm_div,Complex.norm_natCast]
  norm_num
  exact le_of_eq (by field_simp)

theorem poisson_cf {r : ℝ≥0} {Y : Ω → ℕ} (hm : Measurable Y)
    (hl : P.map Y = poissonMeasure r) (x t : ℝ) :
    charFun (P.map (fun ω => x * ((Y ω:ℝ) - r))) t =
      Complex.exp (r * (Complex.exp ((x*t:ℝ) * Complex.I) - 1 - (x*t:ℝ) * Complex.I)) := by
  have h : Measurable (fun ω => (Y ω:ℝ)) := (measurable_of_countable _).comp hm
  rw [charFun_map_mul_comp (f:=fun ω => (Y ω:ℝ) - r) (h.sub measurable_const).aemeasurable]
  have he : P.map (fun ω => (Y ω:ℝ) - r) =
      ((P.map Y).map Nat.cast).map (· + - (r:ℝ)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) hm]
    rfl
  rw [he,hl,charFun_map_add_const,charFun_map_cast_poissonMeasure,← Complex.exp_add,
    Real.inner_apply]
  congr 1
  push_cast
  ring

end SHEClosed.Actual.Tight
