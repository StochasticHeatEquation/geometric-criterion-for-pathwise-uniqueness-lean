import R4Order
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

theorem densities_le {x y : State} {f g : ℝ → ℝ≥0} (hf : Measurable f)
    (hx : x.toMeasure = Paths.densityMeasure f) (hy : y.toMeasure = Paths.densityMeasure g)
    (h : x.toMeasure ≤ y.toMeasure) : f ≤ᵐ[volume] g := by
  have he : (fun z => (f z : ℝ≥0∞)) ≤ᵐ[volume] (fun z => (g z : ℝ≥0∞)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.coe_nnreal_ennreal
    intro S hS _
    have hs := h S
    rw [hx,hy,Paths.densityMeasure,Paths.densityMeasure,
      withDensity_apply _ hS,withDensity_apply _ hS] at hs
    exact hs
  exact he.mono fun _ hz => ENNReal.coe_le_coe.mp hz

theorem excess_density {x y : State} {f g : ℝ → ℝ≥0} (hf : Measurable f)
    (hx : x.toMeasure = Paths.densityMeasure f) (hy : y.toMeasure = Paths.densityMeasure g)
    (h : x.toMeasure ≤ y.toMeasure) :
    (excess x y).toMeasure = Paths.densityMeasure (fun z => g z - f z) := by
  have he : Paths.densityMeasure (fun z => g z - f z) + x.toMeasure = y.toMeasure := by
    rw [hx,hy,Paths.densityMeasure,Paths.densityMeasure,Paths.densityMeasure,
      ← withDensity_add_right _ hf.coe_nnreal_ennreal]
    apply withDensity_congr_ae
    filter_upwards [densities_le hf hx hy h] with z hz
    change ↑(g z - f z) + (f z : ℝ≥0∞) = ↑(g z)
    rw [← ENNReal.coe_add,tsub_add_cancel_of_le hz]
  change y.toMeasure - x.toMeasure = _
  rw [← he,Measure.add_sub_cancel]

def diff (u v : Paths.Field Ω) : Paths.Field Ω := fun t ω y => v t ω y - u t ω y

theorem diff_pred (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (diff u v) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have mu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have mv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hv
  exact mv.sub mu

theorem pred_section (hu : Paths.PredictableField F.predictable u) (t : ℝ≥0) (ω : Ω) :
    Measurable (u t ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have mu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact mu.comp ((measurable_const (a:=(t,ω))).prodMk measurable_id)

end DotCM.Fields
#check @DotCM.Fields.densities_le
#print axioms DotCM.Fields.densities_le
#check @DotCM.Fields.excess_density
#print axioms DotCM.Fields.excess_density
#check @DotCM.Fields.diff_pred
#print axioms DotCM.Fields.diff_pred
#check @DotCM.Fields.pred_section
#print axioms DotCM.Fields.pred_section
