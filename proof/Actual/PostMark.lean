import Actual.PulseSlice
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

def jumpMass (ν : Measure Point) (w : Point → ℝ) (t : ℝ≥0) : Measure ℝ :=
  (ν.withDensity fun z => ENNReal.ofReal (if z.1 = t then w z else 0)).map (fun z => z.2.1)

/-- Finite observation after the updates at time t. The zero convention
outside the finite event is irrelevant simultaneously for every t > 0. -/
def post (u : ℝ → ℝ≥0) (ν : Measure Point) (w : Point → ℝ) (t : ℝ≥0) :
    FiniteMeasure ℝ := by
  classical
  let M := Paths.densityMeasure u + jumpMass ν w t
  exact if h : IsFiniteMeasure M then ⟨M,h⟩ else 0

variable {u : ℝ → ℝ≥0} {ν : Measure Point} {w : Point → ℝ}

theorem instant_source (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (ht : 0 < t) :
    instant (source hw hi) t = fun z => if z.1 = t then w z else 0 := by
  funext z
  by_cases hz : z.1 = t <;> simp [instant,source,activeValue,block,hz,ht]

theorem jump_finite (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (ht : 0 < t) : IsFiniteMeasure (jumpMass ν w t) := by
  have hf := isFiniteMeasure_withDensity_ofReal (instant_int (source hw hi) t).2
  rw [instant_source hw hi ht] at hf
  unfold jumpMass
  infer_instance

theorem density_finite (hu : Integrable fun x => (u x : ℝ)) :
    IsFiniteMeasure (Paths.densityMeasure u) := by
  simpa only [Paths.densityMeasure,ENNReal.ofReal_coe_nnreal] using
    isFiniteMeasure_withDensity_ofReal hu.2

theorem post_coe (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (ht : 0 < t) (hu : Integrable fun x => (u x : ℝ)) :
    (post u ν w t).toMeasure = Paths.densityMeasure u + jumpMass ν w t := by
  let := jump_finite hw hi ht
  let := density_finite hu
  have h : IsFiniteMeasure (Paths.densityMeasure u + jumpMass ν w t) := inferInstance
  unfold post
  dsimp only
  erw [dite_eq_left h]
  rfl

theorem post_integral (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (ht : 0 < t) (hu : Integrable fun x => (u x : ℝ)) (hm : Measurable u)
    (hp : ∀ z, 0 ≤ w z) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂post u ν w t) = (∫ x, (u x : ℝ) * f x) +
      (∫ z, instant (source hw hi) t z * f z.2.1 ∂ν) := by
  let := jump_finite hw hi ht
  let := density_finite hu
  rw [post_coe hw hi ht hu,integral_add_measure (f.integrable _) (f.integrable _),
    Paths.densityMeasure,integral_withDensity_eq_integral_smul hm,jumpMass,
    integral_map (show Measurable (fun z : Point => z.2.1) from measurable_fst.comp measurable_snd).aemeasurable f.continuous.aestronglyMeasurable,
    instant_source hw hi ht,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z : Point => if z.1 = t then w z else 0) from
        Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) hw measurable_const).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine congrArg₂ HAdd.hAdd rfl ?_
  apply integral_congr_ae
  filter_upwards with z
  have hz : 0 ≤ (if z.1 = t then w z else 0) := by
    split <;> [apply hp; exact le_rfl]
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

end SHEClosed.Actual.Slice
