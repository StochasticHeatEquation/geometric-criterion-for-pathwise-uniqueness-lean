import Unified.Local17.JointScale

/-! For t > 0 the state law is the inverse zoom of the unit-time law.
This gives joint measurability directly in the Giry measurable space,
without any Borel identification or continuity assumption on the kernel. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k : ℝ}

theorem inverse_scale (z : scaling K k) {t : ℝ≥0} (ht : 0 < t) (μ : FM) :
    (K 1 (focus t k 0 μ)).map (focus (t:ℝ)⁻¹ k 0) = K t μ := by
  have p := NNReal.coe_pos.mpr ht
  have e := z t t 0 p p.le le_rfl μ
  rw [Real.toNNReal_coe, div_self p.ne', Real.toNNReal_one] at e
  rw [← e, Measure.map_map (focus_meas _ _ _) (focus_meas _ _ _)]
  have inv : focus (t:ℝ)⁻¹ k 0 ∘ focus t k 0 = id := by
    funext ν
    rw [Function.comp_apply, focus_mul (inv_pos.mpr p) p, mul_inv_cancel₀ p.ne',focus_one]
    rfl
  rw [inv,Measure.map_id]

private theorem indexed_map_meas {S T U : Type*}
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
    (R : Kernel S T) [IsMarkovKernel R] (f : S → T → U)
    (m : Measurable (Function.uncurry f)) :
    Measurable (fun p => (R p).map (f p)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have e : (fun p => (R p).map (f p) A) =
      fun p => R p (Prod.mk p ⁻¹' (Function.uncurry f ⁻¹' A)) := by
    funext p
    have mp : Measurable (f p) := m.comp (measurable_const.prodMk measurable_id)
    exact Measure.map_apply mp hA
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ := R) (m hA)

set_option maxHeartbeats 800000 in
private theorem inverse_map_meas (R : Kernel (ℝ≥0 × FM) FM) [IsMarkovKernel R] (k : ℝ) :
    Measurable (fun p : ℝ≥0 × FM => (R p).map (focus (p.1:ℝ)⁻¹ k 0)) := by
  have mt : Measurable (fun p : ℝ≥0 × FM => (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have m : Measurable (fun p : (ℝ≥0 × FM) × FM => focus (p.1.1:ℝ)⁻¹ k 0 p.2) :=
    (scale_meas k).comp ((mt.comp measurable_fst).inv.prodMk measurable_snd)
  exact indexed_map_meas R (fun p => focus (p.1:ℝ)⁻¹ k 0) m

theorem joint_of_scaling [IsMarkovKernel (K 1)] (z : scaling K k) : jointLaw K := by
  classical
  let φ := fun p : ℝ≥0 × FM => focus p.1 k 0 p.2
  have mt : Measurable (fun p : ℝ≥0 × FM => (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have mφ : Measurable φ := (scale_meas k).comp (mt.prodMk measurable_snd)
  have mr : Measurable (fun p : ℝ≥0 × FM =>
      (K 1 (φ p)).map (focus (p.1:ℝ)⁻¹ k 0)) :=
    inverse_map_meas ((K 1).comap φ mφ) k
  have mz : MeasurableSet {p : ℝ≥0 × FM | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have e : (fun p : ℝ≥0 × FM => K p.1 p.2) =
      fun p => if p.1 = 0 then K 0 p.2 else (K 1 (φ p)).map (focus (p.1:ℝ)⁻¹ k 0) := by
    funext p
    by_cases h : p.1 = 0
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]
      exact (inverse_scale z (pos_of_ne_zero h) p.2).symm
  unfold jointLaw
  rw [e]
  exact Measurable.ite mz ((K 0).measurable.comp measurable_snd) mr

end Unified.Local17.Physical
