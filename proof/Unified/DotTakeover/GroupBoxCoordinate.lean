import Unified.DotTakeover.GroupBoxZoom

/- An exact first moment for the unconditioned zoom, using before-time
   evaluations from Actual.Before directly on the given weak solution. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight
open Unified.Local17.Physical (FM focus focus_meas moment focus_moment centered moment_meas
  wide_time)
open SHEClosed.Joint (scaling)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}
    {T b : ℝ≥0} {a γ k H C L : ℝ} {n : ℕ}


omit m in
theorem moment_ge_zero (ν : FM) (t : ℝ) : 0 ≤ moment ν t :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

def Probe (P : Measure Ω) (X : Paths.Process Ω) (μ : FM) (T : ℝ≥0) : Prop :=
  ∀ S : ℝ≥0, T < S → Integrable (back X S 0 T) P ∧
    (∫ w, back X S 0 T w ∂P) = HeatStart.evolve μ S 0

theorem zoom_expectation (hp : Probe P X μ T) (hb : 0 < b)
    (he : (T:ℝ) + b = 1) (k : ℝ) :
    Integrable (fun w => moment (state X T b k w) 128) P ∧
    (∫ w, moment (state X T b k w) 128 ∂P) =
      (b:ℝ)^(-k) * moment μ (1+127*b) := by
  have hb₀ := NNReal.coe_pos.mpr hb
  let S : ℝ≥0 := T + b*128
  have e : (S:ℝ) = (T:ℝ) + (b:ℝ)*128 := by simp [S]
  have hS : T < S := NNReal.coe_lt_coe.mp (by rw [e]; linarith)
  obtain ⟨hi,hc⟩ := hp S hS
  have eq : back X S 0 T = fun w => moment (X T w) ((b:ℝ)*128) := by
    funext w
    rw [back,centered,e,add_sub_cancel_left]
  rw [eq] at hi hc
  rw [centered,show (S:ℝ) = 1+127*b by linarith] at hc
  simp_rw [state,focus_moment hb₀,integral_const_mul,hc]
  exact ⟨hi.const_mul _,trivial⟩

theorem zoom_estimate (hp : Probe P X μ T) (hx : μ ∈ K L)
    (ht : 0 < T) (hb : 0 < b) (he : (T:ℝ) + b = 1) (k : ℝ) :
    (∫⁻ w, ‖moment (state X T b k w) 128‖ₑ ∂P) ≤
      ENNReal.ofReal ((b:ℝ)^(-k) * (Real.sqrt 128 * L)) := by
  obtain ⟨hi',hc⟩ := zoom_expectation hp hb he k
  have hn : ∀ w, 0 ≤ moment (state X T b k w) 128 := fun w => moment_ge_zero _ _
  rw [lintegral_congr (fun w => Real.eNorm_of_nonneg (hn w)),
    ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn),hc]
  have ht' : (1+127*(b:ℝ)) ∈ Icc (1:ℝ) 128 := by
    constructor
    · linarith [NNReal.coe_pos.mpr hb]
    · linarith [NNReal.coe_pos.mpr ht]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((wide_time ht' μ).trans
      (mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _))) (Real.rpow_nonneg b.val_nonneg _))

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.zoom_expectation
#print axioms SHEClosed.Actual.BoxTight.zoom_estimate
