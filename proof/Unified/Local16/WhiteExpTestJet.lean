import Unified.Local16.ExpSmooth

open MeasureTheory Set SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16

def whitePhi (δ : ℝ≥0) (A f : ℝ → ℝ) (s x : ℝ) :=
  Real.exp ((1 - s / (δ:ℝ)) * A x) * f x

def whiteDt (δ : ℝ≥0) (A f : ℝ → ℝ) (s x : ℝ) :=
  -(A x / (δ:ℝ)) * whitePhi δ A f s x

/-- The deterministic profile estimates only read A, K and the duration.
The auxiliary index below is internal to the record, independent of the noise exponent. -/
theorem white_profile {A f : ℝ → ℝ} {δ : ℝ≥0} {K L b D : ℝ}
    (hd : 0 < δ) (hD : D = 32 ∨ D = 128)
    (ha : ContDiff ℝ ∞ A) (hs : HasCompactSupport A) (hA : ∀ x, |A x| ≤ K)
    (hL : 0 ≤ L) (h₁ : ∀ x, |deriv A x| ≤ L) (h₂ : ∀ x, |deriv (deriv A) x| ≤ L)
    (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ b)
    (henv : ∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤ b * heatKernel (D/3) x) :
    let φ := whitePhi δ A f
    (∃ B, WeakTime.Smooth δ φ (whiteDt δ A f) B) ∧
    (∀ s ∈ Icc (0:ℝ) (δ:ℝ), ∀ x, |φ s x| + |deriv (φ s) x| +
      |Mild.spaceDeriv φ s x| ≤ Control.jetCost K L b * heatKernel (D/3) x) := by
  have hcomp : IsCompact (tsupport A) := hs
  let a : Stable.Index := ⟨3/2,by norm_num⟩
  let c : Control a := ⟨δ,0,1/a.val,K,A,tsupport A,NNReal.coe_pos.mpr hd,le_rfl,
    ⟨le_rfl,by norm_num [a]⟩,ha.continuous.measurable,subset_closure,
    hcomp.measurableSet,hcomp.measure_lt_top.ne,hA⟩
  have h : Control.Profile c D b L f := ⟨ha,hf,hb,hL,h₁,h₂,henv⟩
  have hpos : 0 < D := by rcases hD with rfl|rfl <;> norm_num
  exact ⟨h.regular hpos (T := δ) le_rfl,fun _ ht => h.jet ht⟩

end Unified.Local16
