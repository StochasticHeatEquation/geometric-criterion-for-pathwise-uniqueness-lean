import Unified.ResolveBalanceBase
import Unified.ResolveSourceBase
import Unified.ResolveUntilt

/-! Recenter the backward heat test at the upper endpoint of an arbitrary time interval. -/
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Resolve.Balance
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem recenter (he : TiltEquation P F X u a j)
    (h : Shift.RandomPaths P F a ξ X u) (f : Probe)
    (hb : ∀ (t : ℝ≥0) (R : ℝ), (t:ℝ) < R →
      Integrable (Function.uncurry (fun v : ℝ => price u a j f R v.toNNReal))
        ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P))
    (s : ℝ) (hs : 0 ≤ s) (d : ℝ) (hd : 0 ≤ d) (r : ℝ) (hr : 0 < r) :
    observed P X f (s+d) r = observed P X f s (r+d) +
      ∫ v in Ioc s (s+d), source P X u a j f v (s+d+r-v) := by
  have hsd := add_nonneg hs hd
  have hR : ((s+d).toNNReal:ℝ) < s+d+r := by rw [Real.coe_toNNReal _ hsd]; linarith
  have ht := he.untilt (f:=f) (r:=s+d+r) (s:=s.toNNReal) (t:=(s+d).toNNReal) h (hb _ _ hR)
    (Real.toNNReal_mono (le_add_of_nonneg_right hd)) hR
  rw [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ hsd,
    show s+d+r-(s+d) = r by ring,show s+d+r-s = r+d by ring] at ht
  rw [observed_eq h, observed_eq h,ht]
  refine congrArg ((∫ ω, (f.flow (r+d)).test (X s.toNNReal ω) ∂P) + ·) ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  unfold source
  rw [Real.coe_toNNReal _ (hs.trans hv.1.le), show v+(s+d+r-v) = s+d+r by ring]


theorem smooth_deriv (he : TiltEquation P F X u a j)
    (h : Shift.RandomPaths P F a ξ X u) (f : Probe)
    {T : ℝ≥0} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (hb : ∀ (t : ℝ≥0) (R : ℝ), (t:ℝ) < R →
      Integrable (Function.uncurry (fun v : ℝ => price u a j f R v.toNNReal))
        ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P))
    (hc : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ContinuousOn (source P X u a j f s) (Ioi 0))
    (hd : ∀ U > 0, ∀ b > 0, ∀ c > b, ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 U) ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 U), ∀ r ∈ Icc b c, |source P X u a j f s r| ≤ H s)
    {w : ℝ} (hw : 0 < w) :
    HasDerivWithinAt (fun y => (f.smooth y).result (occupation P X T l))
      (2*w*(l*(f.smooth w).result (occupation P X T l) +
        exp (-l*T)*(f.smooth w).result (P.map (X T)) - (f.smooth w).result (P.map ξ) -
        ∫ s in Ioc (0:ℝ) (T:ℝ), exp (-l*s)*source P X u a j f s (w^2))) (Ici w) w := by
  have ht := flow_deriv h f hT hl (G:=source P X u a j f) (source_measurable h j f)
    hc hd (recenter he h f hb) (r:=w^2) (sq_pos_of_pos hw)
  have hv := square (fun y => (f.smooth y).result (occupation P X T l)) hw ht
  rw [show f.flow (w^2) = f.smooth w by rw [Probe.flow, Real.sqrt_sq hw.le]] at hv
  exact hv

end Unified.Resolve.Balance
