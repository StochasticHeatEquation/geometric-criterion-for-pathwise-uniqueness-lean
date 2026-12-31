import PathCanonical22
import CriticalZoom

noncomputable section
open MeasureTheory Set Filter Unified CriticalGeometry
open scoped NNReal ENNReal
open SHEUnified.Group22.PathReader

namespace SHEUnified.K3.Density

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω}

/-- One jointly measurable reader of the right states at all rescaled times.
The exceptional set in ω is common to all times, including time one. -/
theorem read_states (mx : ∀ t, Measurable (X t))
    (cx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (b δ : ℝ) :
    ∃ u : Ω → ℝ × ℝ → ℝ≥0, Measurable (Function.uncurry u) ∧
      Measurable (fun p : Ω × ℝ × ℝ => (u p.1 p.2 : ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, (X (b+δ*t).toNNReal ω : Measure ℝ) ≪ volume →
        (X (b+δ*t).toNNReal ω : Measure ℝ) =
          Paths.densityMeasure (fun y => u ω (t,y)) := by
  classical
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null (ae_iff.mp cx)
  let Y : Paths.Process Ω := fun t ω => if ω ∈ N then 0 else X t ω
  have my (t) : Measurable (Y t) := Measurable.ite mN measurable_const (mx t)
  have cy (ω : Ω) : IsCadlag (fun t => Y t ω) := by
    by_cases h : ω ∈ N
    · simp only [Y,ite_eq_left h]
      exact IsCadlag.const
    · simp only [Y,ite_eq_right h]
      exact of_not_not fun bad => h (hN bad)
  let u : Ω → ℝ × ℝ → ℝ≥0 :=
    fun ω p => canonical (Y (b+δ*p.1).toNNReal ω) p.2
  have mu : Measurable (Function.uncurry u) := by
    have a : Measurable (fun p : Ω × ℝ × ℝ => (p.1,b+δ*p.2.1)) := by fun_prop
    have h := (measurePathJoint Y my cy).comp a
    have k := canonical_measurable.comp
      (h.prodMk (show Measurable (fun p : Ω × ℝ × ℝ => p.2.2) from measurable_snd.snd))
    exact k
  refine ⟨u,mu,NNReal.continuous_coe.measurable.comp mu,?_⟩
  have outside : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using zN)
  filter_upwards [outside] with ω hω
  intro t ha
  simpa only [u,Y,ite_eq_right hω] using canonical_density (X (b+δ*t).toNNReal ω) ha

#check read_states
#print axioms read_states
end SHEUnified.K3.Density
