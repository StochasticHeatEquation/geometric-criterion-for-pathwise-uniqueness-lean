import R4Pair
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Classical
variable {A : Set Ω} {s h : ℝ≥0} {k x : ℝ} {z z' : Ω → Strong.Cad}

theorem matched (hh : 0 < h)
    (hD : ∀ t ω, ∃ m : State, X t ω = Physical.focus h k x m ∧
      m.toMeasure = if ω ∈ A ∧ (cut s z (h*t) ω).toMeasure ≤ (cut s z' (h*t) ω).toMeasure then
        (cut s z' (h*t) ω).toMeasure - (cut s z (h*t) ω).toMeasure else 0)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Order s z z' ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = selected A (view s h k x z) (view s h k x z') t ω := by
  filter_upwards [ho] with ω hω
  intro t
  obtain ⟨m,hm,hm'⟩ := hD t ω
  rw [hm,selected]
  by_cases hA : ω ∈ A
  · have hu : (cut s z (h*t) ω).toMeasure ≤ (cut s z' (h*t) ω).toMeasure := hω hA (h*t)
    rw [ite_eq_left (And.intro hA hu)] at hm'
    have e : m = excess (cut s z (h*t) ω) (cut s z' (h*t) ω) := Subtype.ext hm'
    rw [e,ite_eq_left hA,(focus_excess hh k x hu).1]
    rfl
  have he : m = 0 := by
    apply Subtype.ext
    rw [ite_eq_right (fun h => hA h.1)] at hm'
    exact hm'
  rw [ite_eq_right hA,he,Physical.focus_zero]

theorem replace (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (d : SpatialData P F γ Y u H) :
    SpatialData P F γ X u H := by
  refine ⟨?_,d.pred,?_,d.amplitude,d.coeff,d.square⟩
  · filter_upwards [h,d.cadlag] with ω he hc
    simp only [he]
    exact hc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,d.left] with p he hl
  simp only [he]
  exact hl

end DotCM.Fields
#check @DotCM.Fields.matched
#print axioms DotCM.Fields.matched
#check @DotCM.Fields.replace
#print axioms DotCM.Fields.replace
