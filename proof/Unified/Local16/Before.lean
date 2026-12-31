import Unified.Local16.Campbell
import Unified.Local16.Test

/-! Predictable compensation on a closed horizon for an unbounded field. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem campbell_before {f g : Ω × Point → ℝ} (hf : MarkedPredictable F f)
    (hg : MarkedPredictable F g) (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (f (ω,p)) * ENNReal.ofReal (g (ω,p)) ∂D.N ω ∂P) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (f (ω,p)) * ENNReal.ofReal (g (ω,p))
        ∂intensity a ∂P := by
  let k := fun z : Ω × Point => ENNReal.ofReal (f z) * ENNReal.ofReal (g z)
  let B := {z : Ω × Point | z.2 ∈ before T}
  have hm : Measurable (B.indicator k) :=
    (hf.measurable.ennreal_ofReal.mul hg.measurable.ennreal_ofReal).indicator
      (measurable_snd (before_meas T))
  have he (N : Measure Point) (ω : Ω) :
      (∫⁻ p, B.indicator k (ω,p) ∂N) = ∫⁻ p in before T, k (ω,p) ∂N := by
    rw [← lintegral_indicator (before_meas T)]
    exact lintegral_congr fun _ => rfl
  let r := fun z : (ℝ≥0 × Ω) × ℝ × ℝ => (z.1.2,z.1.1,z.2)
  have hr : Measurable[F.predictable.prod inferInstance] (fun z => B.indicator k (r z)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := by
      apply measurable_of_Ioi
      intro s
      convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
      ext p
      simp
    exact ((Measurable.ennreal_ofReal hf).mul (Measurable.ennreal_ofReal hg)).indicator
      (measurableSet_le (ht.comp measurable_fst) (measurable_const (a := T)))
  have hu : (∫⁻ ω, ∫⁻ p, B.indicator k (ω,p) ∂D.N ω ∂P) =
      ∫⁻ z, B.indicator k z ∂P.prod (intensity a) := (campbell D hr).2
  rw [lintegral_prod _ hm.aemeasurable] at hu
  simp_rw [he] at hu
  exact hu

namespace Test

def guard (w : Test a F) {f : Ω × Point → ℝ} (hf : MarkedPredictable F f) : Test a F where
  k z := if 0 < f z then w.k z else 0
  A := w.A
  pred := Measurable.ite (measurableSet_lt measurable_const hf) w.pred measurable_const
  binary z := by split_ifs <;> first | exact w.binary z | exact Or.inl rfl
  supp z hz := by simp [w.supp z hz]

end Test
end Unified.Local16
