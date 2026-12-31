import CMHeatGrid
import Unified.Local17.ZoomJumpEquation
import Unified.Local17.ZoomWalsh

/-! Dilation of the regularized coefficient and its actual activation set. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open Unified.Local17 Zoom
open Physical (focus powerIndex FM)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {T : ℝ≥0} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω}

def zoomFixed (b : Fixed α) (hT : 0 < T) (k x : ℝ) : Fixed α where
  ξ := (T:ℝ)^(-k)*b.ξ
  pos := mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _) b.pos
  A := (fun y => x+Real.sqrt T*y) ⁻¹' b.A
  interval := by
    have hm : Monotone (fun y => x+Real.sqrt T*y) :=
      fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) _
    exact ⟨fun _ ha _ hb _ h => b.interval.out ha hb ⟨hm h.1,hm h.2⟩⟩
  bounded := by
    intro ha
    have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
    have mc : Continuous (fun y : ℝ => (y-x)/Real.sqrt T) := by fun_prop
    apply ((Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,(b.bounded ha).closure⟩).image mc).isBounded.subset
    intro y hy
    exact ⟨x+Real.sqrt T*y,subset_closure hy,by dsimp only; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne']⟩
  full := by intro ha; rw [b.full ha,preimage_univ]

omit m in
theorem zoom_amplitude (b : Fixed α) (hT : 0 < T) (k γ x : ℝ)
    (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (amplitude (zoomFixed b hT k x).scheme γ (field T k x u) t ω y : ℝ) =
      ((T:ℝ)^(-k))^γ * (amplitude b.scheme γ u (T*t) ω (x+Real.sqrt T*y) : ℝ) := by
  have hp : 0 < (T:ℝ)^(-k) := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _
  by_cases ha : x+Real.sqrt T*y ∈ b.A
  · simp only [Fixed.scheme,amplitude,zoomFixed,mem_preimage,ha,ite_true,field_coe hT,
      ←mul_add,Real.mul_rpow hp.le (add_nonneg (NNReal.coe_nonneg _) b.pos.le),
      Real.mul_rpow hp.le b.pos.le,←mul_sub,Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hp.le γ),mul_zero]
  · simp [Fixed.scheme,amplitude,zoomFixed,ha]

end DotCM.Mix
#check @DotCM.Mix.zoom_amplitude
#print axioms DotCM.Mix.zoom_amplitude
