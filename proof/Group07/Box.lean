import Group07.Restriction
import SHEClosed.Conditional.HeatTail

open Filter Set MeasureTheory SHEClosed.Conditional
open scoped Topology ENNReal
noncomputable section
namespace Unified.Group07

theorem box_restrict {t T : ℝ} (ht : t ≤ T) :
    box t = (box T).restrict (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)) := by
  unfold box
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
  exact (Measure.restrict_restrict_of_subset
    (prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl)).symm

theorem lift_box {t T : ℝ} (ht : t ≤ T) {μ : Measure (ℝ × ℝ)} (he : μ = box T)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    ∃ h : box t ≤ μ, ∃ A : ℕ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ m x, ‖A m x‖ ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun m => A m x) atTop (𝓝 0)) ∧
      ∀ m x, ‖A m x‖ₑ = ‖basisTail e m (restrictL2 h x)‖ₑ := by
  have h : box t = μ.restrict (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)) := by
    rw [he]
    exact box_restrict ht
  have hl : box t ≤ μ := h.le.trans Measure.restrict_le_self
  obtain ⟨J⟩ := exists_extension (measurableSet_Ioo.prod MeasurableSet.univ) h
  exact ⟨hl,liftedTail hl J e⟩

end Unified.Group07

#check Unified.Group07.box_restrict
#print axioms Unified.Group07.box_restrict
#check Unified.Group07.lift_box
#print axioms Unified.Group07.lift_box
