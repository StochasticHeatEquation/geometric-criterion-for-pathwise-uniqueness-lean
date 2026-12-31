import Unified.Theory12.Drift
import Unified.Theory12.Truncate
import Unified.Theory12.Joint

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {ν : Measure (ℝ≥0 × ℝ)} [IsFiniteMeasure ν]
  {f : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

def unmarked (f : ℝ≥0 → Ω → ℝ → ℝ) (p : Ω × ℝ≥0 × ℝ) := f p.2.1 p.1 p.2.2

def project (p : Ω × ℝ≥0 × ℝ) : ℝ × ℝ := (p.2.1, p.2.2)

theorem project_meas : Measurable (project (Ω := Ω)) := by unfold project; fun_prop

omit [IsProbabilityMeasure P] [IsFiniteMeasure ν] in
theorem strip_L2 (hν : ν ≤ clockMeasure.prod volume) (hi : MemLp (plain f) 2 (baseMeasure P)) :
    MemLp (unmarked f) 2 (P.prod ν) := by
  have : SigmaFinite clockMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let e := measurePreserving_prodAssoc P clockMeasure (volume : Measure ℝ)
  exact (hi.comp_measurePreserving (MeasurePreserving.symm MeasurableEquiv.prodAssoc e)).mono_measure
    (Measure.prod_mono le_rfl hν)

omit [IsProbabilityMeasure P] [IsFiniteMeasure ν] in
theorem strip_limit (hν : ν ≤ clockMeasure.prod volume) (hi : MemLp (plain f) 2 (baseMeasure P))
    (hiu : ∀ n, MemLp (plain (u n)) 2 (baseMeasure P))
    (hl : Tendsto (fun n => ∫ z, (plain (u n) z - plain f z)^2 ∂baseMeasure P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (unmarked (u n) z - unmarked f z)^2 ∂P.prod ν) atTop (𝓝 0) := by
  have : SigmaFinite clockMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let e := measurePreserving_prodAssoc P clockMeasure (volume : Measure ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  have he := (MeasurePreserving.symm MeasurableEquiv.prodAssoc e)
  exact (integral_mono_measure (Measure.prod_mono (le_rfl (a := P)) hν)
    (ae_of_all _ fun _ => sq_nonneg _) (((hiu n).sub hi).comp_measurePreserving he).integrable_sq).trans_eq
      (he.integral_comp' (fun z => (plain (u n) z - plain f z)^2))

def compensated (D : Stable.MarkedPRM a P F) {K : ℝ} (hK : 0 < K)
    (hν : ν ≤ clockMeasure.prod volume) {b : ℝ × ℝ → ℝ} {C : ℝ} (hb : Measurable b)
    (hc : ∀ z, ‖b z‖ ≤ C) (h : PredictableField F f) (hi : MemLp (plain f) 2 (baseMeasure P)) :=
  markTestIntegral D hb hc (stamped_pred K h) (stamped_L2 a hK h hi) -
    (∫ z in Set.Ioi K, z ∂Stable.marks a) •
      driftLp (weight_L2 hb hc project_meas (strip_L2 hν hi))

theorem compensated_limit (D : Stable.MarkedPRM a P F) {K : ℝ} (hK : 0 < K)
    (hν : ν ≤ clockMeasure.prod volume) (v : ℝ) (g : ℝ →ᵇ ℝ)
    (h : PredictableField F f) (hi : MemLp (plain f) 2 (baseMeasure P))
    (hu : ∀ n, PredictableField F (u n)) (hiu : ∀ n, MemLp (plain (u n)) 2 (baseMeasure P))
    (hl : Tendsto (fun n => ∫ z, (plain (u n) z - plain f z)^2 ∂baseMeasure P) atTop (𝓝 0)) :
    Tendsto (fun n => compensated D hK hν (grid_meas n v g) (grid_bound n v g) (hu n) (hiu n))
      atTop (𝓝 (compensated D hK hν (line_meas v g) (line_bound v g) h hi)) :=
  (truncated_terminal D hK v g h hi hu hiu hl).sub
    ((drift_terminal v g project_meas (strip_L2 hν hi) (fun n => strip_L2 hν (hiu n))
      (strip_limit hν hi hiu hl)).const_smul (∫ z in Set.Ioi K, z ∂Stable.marks a))

end Unified.Theory12
