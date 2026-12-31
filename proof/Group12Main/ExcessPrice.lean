import Group12Main.ExcessLaplace
import Group12Main.Excess

/- The excess field is only a representation of the coefficient.
   The spatial and near-slice estimates use the actual density v. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup Unified.Local18
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Z : Paths.Process Ω} {μ δ : FM} {u v : Paths.Field Ω}
    {p : Parameters} {l j α γ : ℝ}

def excessField (j : ℝ) (u v : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => ((u t ω y + v t ω y)^j - (u t ω y)^j : ℝ≥0) ^ (1/j)

theorem field_pred (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (j : ℝ) :
    Paths.PredictableField F.predictable (excessField j u v) := by
  unfold Paths.PredictableField at *
  exact ((((hu.add hv).pow_const j).sub (hu.pow_const j)).pow_const (1/j))

omit m in
theorem field_pow (hj : 0 < j) (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (excessField j u v t ω y)^j =
      (u t ω y + v t ω y)^j - (u t ω y)^j := by
  rw [excessField,← NNReal.rpow_mul,one_div,inv_mul_cancel₀ hj.ne',NNReal.rpow_one]

omit m in
theorem field_intensity (hj : 0 < j) (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (excessField j u v t ω y : ℝ≥0∞)^j =
      intensity j (u t ω y) (v t ω y) := by
  rw [← ENNReal.coe_rpow_of_nonneg _ hj.le,field_pow hj,ENNReal.coe_sub,
    ENNReal.coe_rpow_of_nonneg _ hj.le,ENNReal.coe_rpow_of_nonneg _ hj.le,
    ENNReal.coe_add,intensity]

omit m in
theorem amplitude_value (ha : 0 < α) (hj : 0 < α*γ)
    (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (excessField (α*γ) u v t ω y)^γ =
      ((u t ω y + v t ω y)^(α*γ) - (u t ω y)^(α*γ) : ℝ≥0)^(1/α) := by
  rw [← field_pow hj,← NNReal.rpow_mul,show α*γ*(1/α) = γ by field_simp]

omit m in
theorem price_bound (hj : 0 < j) (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (excessField j u v t ω y : ℝ)^j ≤ ((u t ω y + v t ω y : ℝ≥0) : ℝ)^j := by
  rw [← NNReal.coe_rpow,← NNReal.coe_rpow,field_pow hj]
  exact NNReal.coe_le_coe.mpr tsub_le_self

theorem price_measurable (hu : Paths.PredictableField F.predictable u) :
    Measurable (fun p : (ℝ × Ω) × ℝ => (u p.1.1.toNNReal p.1.2 p.2 : ℝ)) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono
      (predictable_le_ambient F) le_rfl) le_rfl
  exact measurable_coe_nnreal_real.comp (hm.comp
    ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd))

omit m in
theorem drift_eq (hj : 0 < j) (Z : Paths.Process Ω) (u v : Paths.Field Ω)
    (a b R α : ℝ) (n : ℕ) (l : ℝ) :
    windowDrift Z (excessField j u v) a b R α j n l =
      compensated Z u v a b R α j n l := by
  funext t ω
  simp only [windowDrift,compensated,field_intensity hj]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem excess_data (upper : Evolution p P F (fun _ => μ) X
    (fun t ω y => u t ω y + v t ω y))
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PathData P F p.a δ Z v)
    (he : TiltEquation P F Z (excessField p.j u v) p.a p.j) :
    ExcessTilt.Data p P F (fun _ => δ) Z (excessField p.j u v) := by
  have hm := field_pred hu hv.predictable p.j
  refine ⟨⟨⟨v,hv.adapted,hv.initial,hv.cadlag,hv.gaussian,hv.predictable,hv.leftDensity⟩,
    hm⟩,he,?_⟩
  intro f r t ht
  have hw := f.flow_cont.measurable.comp (show Measurable
    (fun z : (ℝ × Ω) × ℝ => (r-(z.1.1.toNNReal : ℝ),z.2)) by fun_prop)
  refine (source_integrable upper f ht).mono_nonneg
    (((hw.pow_const p.a).mul ((price_measurable hm).pow_const p.j)).aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg ((f.flow _).pos _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) ?_
  filter_upwards with z
  exact mul_le_mul_of_nonneg_left (price_bound (zero_lt_one.trans_le p.hj) u v
    z.1.1.toNNReal z.1.2 z.2) (Real.rpow_nonneg ((f.flow _).pos _) _)

theorem tests_of_tilt (h : ExcessTilt.Data p P F (fun _ => δ) Z (excessField p.j u v))
    (a b R : ℝ) {C : ℝ} (hc : 0 < C) :
    clockTests P Z u v a b R (p.a - p.j) p.j C := by
  intro n i
  let d := p.a - p.j
  let l := Unified.Local18.probe (barrier d p.j C n) i
  have hb : 0 < barrier d p.j C n := by
    have := barrier_pos hc d p.j
    unfold barrier stepRatio
    positivity
  have hl : 0 < l := by unfold l Unified.Local18.probe; positivity
  have he := ExcessTilt.ex_window_laplace h a b R n hl
    (lives_meas h.paths.adapted a b R d p.j C denseHeatGrid n)
  rw [drift_eq (zero_lt_one.trans_le p.hj)] at he
  dsimp only
  rw [sub_add_cancel]
  exact he

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.amplitude_value
#print axioms SHEUnified.Group12.Increment.excess_data
#print axioms SHEUnified.Group12.Increment.tests_of_tilt
