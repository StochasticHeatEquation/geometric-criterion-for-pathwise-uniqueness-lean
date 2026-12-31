import Unified.ResolveBalanceRate
import Unified.ResolveBalanceShift
import Unified.ResolveSource

/-! The discounted heat generator for an actual tilted evolution. -/
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Resolve
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j q : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem TiltEquation.generator (he : TiltEquation P F X u a j)
    (h : Shift.RandomPaths P F a ξ X u) (hf : Shift.Fixed X P)
    (ha : 1 ≤ a) (_ha' : a ≤ 2) (hj : 1 ≤ j) (hq : j ≤ q) (_hq' : q ≤ 2)
    (hb : UniformMoments P u q) {T : ℝ≥0} (hT : 0 < T) {l : ℝ} (hl : 0 < l) :
    Generator (occupation P X T l) (P.map ξ) (P.map (X T)) a j l (exp (-l*T)) := by
  intro f w hw k hk
  have hv := Balance.smooth_deriv he h f hT hl
    (fun _ _ ht => price_integrable h ha hj hq hb f ht)
    (source_continuous h ha hj hq hb f) (source_majorant h ha hj hq hb f) hw.1
  have heq : f.flow (w^2) = f.smooth w := by rw [Probe.flow, Real.sqrt_sq hw.1.le]
  have hk' : ∀ x, k.f x = (f.flow (w^2)).f x ^ a := by rw [heq]; exact hk
  rw [source_rate h hf hj hq hb f k hk' hT hl.le, heq] at hv
  exact hv

end Unified.Resolve
