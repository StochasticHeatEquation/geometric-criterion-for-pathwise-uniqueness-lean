import Unified.VisitPair.ScaleInput
import Unified.Local17.ZoomJumpEquation
import Unified.Local17.ZoomWalsh

/- An arbitrary spatial center is allowed, including for open or half-open
active intervals.  The coefficient is the physical amplitude in Actual.Scheme.
Use exactly the active set and the xi coordinate of G23.Sampling.Profile. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair.Dilation
open Local16 Local17.Zoom
open SHEClosed.Actual (amplitude)

variable {α : ℝ} {T : ℝ≥0}

def params (b : Strong.Fixed α) (hT : 0 < T) (k x : ℝ) : Strong.Fixed α where
  ξ := b.ξ / (T:ℝ)^k
  pos := div_pos b.pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) k)
  A := G23.Sampling.zoom T x b.A
  interval := b.interval.preimage_mono
    (show Monotone (fun z : ℝ => x+Real.sqrt T*z) from fun _ _ h =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))
  bounded ha := by
    have hc : Continuous (fun y : ℝ => (y-x)/Real.sqrt T) := by fun_prop
    apply ((b.bounded ha).isCompact_closure.image hc).isBounded.subset
    intro z hz
    refine ⟨x+Real.sqrt T*z,subset_closure hz,?_⟩
    change (x+Real.sqrt T*z-x)/Real.sqrt T = z
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)).ne']
  full ha := by rw [b.full ha,G23.Sampling.zoom_univ]

theorem amplitude_change {Ω : Type*} (b : Strong.Fixed α) (hT : 0 < T)
    (k γ x : ℝ) (v : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (z : ℝ) :
    (amplitude (params b hT k x).scheme γ (field T k x v) s ω z : ℝ) =
      ((T:ℝ)^(-k))^γ * (amplitude b.scheme γ v (T*s) ω (x+Real.sqrt T*z) : ℝ) := by
  have ht := NNReal.coe_pos.mpr hT
  have hc := (Real.rpow_pos_of_pos ht (-k)).le
  have hm := Real.rpow_nonneg hc γ
  have hv : 0 ≤ (v (T*s) ω (x+Real.sqrt T*z) : ℝ) := NNReal.coe_nonneg _
  have hξ : b.ξ / (T:ℝ)^k = (T:ℝ)^(-k) * b.ξ := by rw [Real.rpow_neg ht.le,div_eq_inv_mul]
  by_cases h : x+Real.sqrt T*z ∈ b.A
  · simp only [Strong.Fixed.scheme,SHEClosed.Actual.amplitude,params,G23.Sampling.zoom,mem_ofPred_eq,
      h,ite_true,Real.coe_toNNReal',field_coe hT,hξ,← mul_add,
      Real.mul_rpow hc (add_nonneg hv b.pos.le),Real.mul_rpow hc b.pos.le,← mul_sub]
    rw [mul_max_of_nonneg _ _ hm,mul_zero]
  · simp [Strong.Fixed.scheme,SHEClosed.Actual.amplitude,params,G23.Sampling.zoom,h]

/-- The two focus implementations have the same underlying finite measure. -/
theorem focus_ident (u k x : ℝ) (μ : State) :
    Local17.Physical.focus u k x μ = Local18.Focus.focus u k x μ := rfl

theorem focus_add (u k x : ℝ) (μ ν : State) :
    Local17.Physical.focus u k x (μ+ν) =
      Local17.Physical.focus u k x μ + Local17.Physical.focus u k x ν := by
  let f := fun y : ℝ => (y-x)/Real.sqrt u
  let a := ENNReal.ofReal (u ^ (-k-1/2))
  have mf : Measurable f := by unfold f; fun_prop
  apply Subtype.ext
  change a • (μ.toMeasure + ν.toMeasure).map f =
    a • μ.toMeasure.map f + a • ν.toMeasure.map f
  rw [Measure.map_add _ _ mf,smul_add]

end Unified.VisitPair.Dilation
