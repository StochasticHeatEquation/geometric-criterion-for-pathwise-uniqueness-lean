import Actual.EndPulse
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable

def spread (μ : FiniteMeasure ℝ) {d : ℝ} (hd : 0 < d) : FiniteMeasure ℝ :=
  ⟨Paths.densityMeasure (fun x => (HeatStart.evolve μ d x).toNNReal),
    density_finite (by simpa only [Real.coe_toNNReal _ (HeatStart.nonneg μ _ _)] using
      HeatStart.integrable μ hd)⟩

theorem spread_test (μ : FiniteMeasure ℝ) {d : ℝ} (hd : 0 < d) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂spread μ hd) = ∫ x, HeatStart.evolve μ d x * f x := by
  have hm : Measurable (fun x => (HeatStart.evolve μ d x).toNNReal) := by
    apply measurable_real_toNNReal.comp
    apply Continuous.measurable
    exact continuous_iff_continuousAt.mpr (fun x =>
      (HeatStart.joint_continuous μ hd x).comp
        (show ContinuousAt (fun y : ℝ => (d,y)) x from continuousAt_const.prodMk_nhds continuousAt_id))
  change (∫ x, f x ∂Paths.densityMeasure (fun x => (HeatStart.evolve μ d x).toNNReal)) = _
  simp only [Paths.densityMeasure,integral_withDensity_eq_integral_smul hm,
    NNReal.smul_def,Real.coe_toNNReal _ (HeatStart.nonneg μ _ _),smul_eq_mul]

variable {ν η : Measure Point} [SFinite ν] [SFinite η] {w : Point → ℝ}
    {u : ℝ → ℝ≥0}

theorem two_sides (hk : 0 < k) (ht : 0 < t) (hm : Measurable u)
    (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    (hη : ∀ᵐ z ∂η, z.1 ≠ t)
    (he : (fun x => (u x : ℝ)) =ᵐ[volume]
      superpose (initial μ hk) (source hw hi) (source hw hj) t) :
    ∃ M : FiniteMeasure ℝ, M.toMeasure = Paths.densityMeasure u ∧
      ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂(if right then post u ν w t else M)) =
        response (initial μ hk) f t +
          (finiteRead ν w (endTest right t f) - finiteRead η w (endTest right t f)) := by
  let I := initial μ hk
  let N := source hw hi
  let B := source hw hj
  have hu : Integrable fun x => (u x : ℝ) :=
    (((emission_int I t).integral_prod_left.add
      (emission_int N t).integral_prod_left).sub (emission_int B t).integral_prod_left).congr he.symm
  refine ⟨⟨Paths.densityMeasure u,density_finite hu⟩,rfl,?_⟩
  intro right f
  cases right
  · change (∫ x, f x ∂Paths.densityMeasure u) = _
    rw [Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
    have hs := integral_sub ((density_int I f t).add (density_int N f t)) (density_int B f t)
    simp only [Pi.add_apply] at hs
    rw [MeasureTheory.integral_add (density_int I f t) (density_int N f t)] at hs
    rw [← no_diagonal I f (ae_of_all _ fun _ => ht.ne),← source_left hw hi,
      ← source_left hw hj,← add_sub_assoc,← hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [NNReal.smul_def,smul_eq_mul,hx,superpose,sub_mul,add_mul]
  · simp only [↓reduceIte]
    rw [(slice_combine hk ht hm hw hp hi hj hη he).2 f,combine,source_response,source_response,
      add_sub_assoc]

end SHEClosed.Actual.Slice
