import Unified.ResolveTransport
import Unified.ResolveTime
import Unified.ResolveOccupBase

/-! Transport for the heat-regularized Laplace transform of an occupation law. -/
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Resolve.Balance

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

def observed (P : Measure Ω) (X : Paths.Process Ω) (f : Probe) (s r : ℝ) :=
  marginal P X (f.flow r).f s

omit [IsProbabilityMeasure P] in
theorem observed_eq (h : Shift.RandomPaths P F a ξ X u) (f : Probe) (s r : ℝ) :
    observed P X f s r = ∫ ω, (f.flow r).test (X s.toNNReal ω) ∂P :=
  marginal_eq h (f.flow r).pos s

theorem observed_integral (h : Shift.RandomPaths P F a ξ X u) (f : Probe)
    (T : ℝ≥0) (l r : ℝ) :
    (∫ s in Ioc (0:ℝ) (T:ℝ), exp (-l*s) * observed P X f s r) =
      (f.flow r).result (occupation P X T l) := by
  rw [occupation_result h]
  simp_rw [observed_eq h]

theorem flow_deriv (h : Shift.RandomPaths P F a ξ X u) (f : Probe)
    {T : ℝ≥0} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    {G : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry G))
    (hgc : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ContinuousOn (G s) (Ioi 0))
    (hd : ∀ U > 0, ∀ b > 0, ∀ c > b, ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 U) ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 U), ∀ r ∈ Icc b c, |G s r| ≤ H s)
    (he : ∀ s ≥ 0, ∀ d ≥ 0, ∀ r > 0,
      observed P X f (s+d) r = observed P X f s (r+d) +
        ∫ v in Ioc s (s+d), G v (s+d+r-v))
    {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun y => (f.flow y).result (occupation P X T l))
      (l*(f.flow r).result (occupation P X T l) + exp (-l*T)*(f.flow r).result (P.map (X T)) -
        (f.flow r).result (P.map ξ) - ∫ s in Ioc (0:ℝ) (T:ℝ), exp (-l*s)*G s r) (Ici r) r := by
  have hdv := transport (observed P X f) G (T:=(T:ℝ)) hT hl
    (fun r _ => marginal_measurable h (f.flow r).pos)
    (fun s _ r _ => marginal_bound h (f.flow r).pos s)
    (fun s _ r _ => marginal_right h (f.flow r).pos s) hg hgc hd he r hr
  have h0 : observed P X f 0 r = (f.flow r).result (P.map ξ) := by
    unfold observed marginal
    rw [Real.toNNReal_zero, Measure.map_congr h.initial]
    rfl
  have h1 : observed P X f T r = (f.flow r).result (P.map (X T)) := by
    unfold observed marginal
    rw [Real.toNNReal_coe]
    rfl
  simp_rw [observed_integral h, h0, h1] at hdv
  rw [add_comm,← add_sub_assoc] at hdv
  exact hdv

theorem square (p : ℝ → ℝ) {w d : ℝ} (hw : 0 < w)
    (h : HasDerivWithinAt (fun y => p (Real.sqrt y)) d (Ici (w^2)) (w^2)) :
    HasDerivWithinAt p (2*w*d) (Ici w) w := by
  have hsq : HasDerivWithinAt (fun y : ℝ => y^2) (2*w) (Ici w) w := by
    simpa using (hasDerivAt_pow 2 w).hasDerivWithinAt (s:=Ici w)
  have hm : MapsTo (fun y : ℝ => y^2) (Ici w) (Ici (w^2)) :=
    fun y hy => pow_le_pow_left₀ hw.le (show w ≤ y from hy) 2
  rw [mul_comm (2*w) d]
  have hq := HasDerivWithinAt.comp (h:=fun y : ℝ => y^2) (h₂:=fun y => p (Real.sqrt y)) w h hsq hm
  refine HasDerivWithinAt.congr (f₁:=p) hq ?_ ?_
  · intro y hy
    simp only [Function.comp_apply, Real.sqrt_sq (hw.le.trans (show w ≤ y from hy))]
  simp only [Function.comp_apply, Real.sqrt_sq hw.le]

end Unified.Resolve.Balance
