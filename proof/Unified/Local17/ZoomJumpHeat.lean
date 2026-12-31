import Unified.Local17.ZoomJumpEquation
import Actual.EndpointNoise

/-! The backward heat test has one extra square-root factor relative
to a spatial test. In particular the cost transport also covers the pole. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open SHEClosed.Actual (Trace endpoint terminal stable_trace)
variable {a : Index} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {ν : FM}

theorem heat_pull (hT : 0 < T) (S : ℝ≥0) (r x y : ℝ) (t : ℝ≥0) (z : ℝ) :
    Mild.onTime S (MildKernel.φ r y) (t/T,(z-x)/Real.sqrt T) =
      Real.sqrt T * Mild.onTime (T*S) (MildKernel.φ ((T:ℝ)*r) (x+Real.sqrt T*y)) (t,z) := by
  have ht := NNReal.coe_pos.mpr hT
  have e : t/T ∈ Ioc 0 S ↔ t ∈ Ioc 0 (T*S) := by
    simp only [mem_Ioc,div_pos_iff_of_pos_right hT,div_le_iff₀' hT]
  unfold Mild.onTime
  by_cases b : t ∈ Ioc 0 (T*S)
  · rw [indicator_of_mem (e.mpr b),indicator_of_mem b]
    simp only [MildKernel.φ,NNReal.coe_div]
    have mul : (T:ℝ)*(r-t/T) = (T:ℝ)*r-t := by rw [mul_sub,mul_div_cancel₀ _ ht.ne']
    by_cases hr : 0 < r-t/T
    · rw [heat_change hT hr,mul]
    · rw [← mul]
      simp [heatKernel,hr,mul_pos_iff_of_pos_left ht]
  · rw [indicator_of_notMem (mt e.mp b),indicator_of_notMem b,mul_zero]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

theorem heat_integral (hT : 0 < T) (hg : γ < 1) (S : ℝ≥0) (r x y : ℝ)
    {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D (timeMarkField γ u
      (Mild.onTime (T*S) (MildKernel.φ ((T:ℝ)*r) (x+Real.sqrt T*y)))) I) :
    let k := powerIndex a.val γ
    Compensated (scaledPRM D hT x)
      (timeMarkField γ (field T k x u) (Mild.onTime S (MildKernel.φ r y)))
      (fun t w => (T:ℝ)^(-k) * I (T*t) w) := by
  intro k
  have b : (T:ℝ)^(-k-1/2) * Real.sqrt T = (T:ℝ)^(-k) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (NNReal.coe_pos.mpr hT),sub_add_cancel]
  have e := marked hT a hg x u (heat_pull hT S r x y)
  dsimp only at e
  rw [show (T:ℝ)^(-powerIndex a.val γ-1/2) * Real.sqrt T = _ from b] at e
  exact integral_change hT e hi

theorem traces (hT : 0 < T) {S : ℝ≥0} (hs : 0 < S) (x y : ℝ)
    (sol : LocalWeakSolution D γ ν X u) :
    let k := powerIndex a.val γ
    let z := x+Real.sqrt T*y
    ∃ M N, Trace P F ν X (T*S) z M ∧
      Trace P (changed F hT) (focus T k x ν) (process T k x X) S y N ∧
      Compensated D (timeMarkField γ u (terminal (T*S) z)) M ∧
      Compensated (scaledPRM D hT x) (timeMarkField γ (field T k x u) (terminal S y)) N ∧
      ∀ᵐ w ∂P, (∀ t, N t w = (T:ℝ)^(-k) * M (T*t) w) ∧
        endpoint (focus T k x ν) S y N w = (T:ℝ)^(-k) * endpoint ν (T*S) z M w := by
  intro k z
  obtain ⟨M,hM,hi⟩ := stable_trace sol (mul_pos hT hs) z
  obtain ⟨N,hN,hj⟩ := stable_trace (local_weak hT x sol) hs y
  have hm := heat_integral hT sol.admissible.2 S S x y (u:=u) (D:=D) (I:=M) hi
  refine ⟨M,N,hM,hN,hi,hj,?_⟩
  filter_upwards [hj.unique hm] with w e
  refine ⟨e,?_⟩
  rw [endpoint,endpoint,e S,evolve hT (NNReal.coe_pos.mpr hs),NNReal.coe_mul,mul_add]

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.heat_pull
#print axioms Unified.Local17.Zoom.Jump.heat_pull
#check Unified.Local17.Zoom.Jump.heat_integral
#print axioms Unified.Local17.Zoom.Jump.heat_integral
#check Unified.Local17.Zoom.Jump.traces
#print axioms Unified.Local17.Zoom.Jump.traces
