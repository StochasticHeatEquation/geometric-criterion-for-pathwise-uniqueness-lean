import Unified.RenewModulus

/-! Measurable localized Hölder controls. The diagonal contributes zero. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift

def holderSize (n : ℕ) (ζ : ℝ) (v : C(ℝ,ℝ≥0)) : ℝ≥0∞ :=
  max (v 0 : ℝ≥0∞) (⨆ x : Icc (-(n:ℝ)) (n:ℝ), ⨆ y : Icc (-(n:ℝ)) (n:ℝ),
    ENNReal.ofReal (dist (v x) (v y) / dist (x:ℝ) (y:ℝ) ^ ζ))

theorem measurable_holderSize (n : ℕ) (ζ : ℝ) : Measurable (holderSize n ζ) := by
  apply LowerSemicontinuous.measurable
  refine (Continuous.lowerSemicontinuous
    (show Continuous (fun v : C(ℝ,ℝ≥0) => (v 0 : ℝ≥0∞)) by fun_prop)).sup ?_
  apply lowerSemicontinuous_iSup
  intro x
  apply lowerSemicontinuous_iSup
  intro y
  apply Continuous.lowerSemicontinuous
  have hm (x : ℝ) : Continuous (fun v : C(ℝ,ℝ≥0) => v x) := by fun_prop
  exact ENNReal.continuous_ofReal.comp (((hm x.val).dist (hm y.val)).div_const _)

theorem holderSize_le {n : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (b : ℝ≥0) (v : C(ℝ,ℝ≥0)) :
    holderSize n ζ v ≤ b ↔ LocalControl n b ζ v := by
  rw [holderSize,max_le_iff,ENNReal.coe_le_coe]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx y hy
    rcases eq_or_ne x y with rfl|hne
    · simp [Real.zero_rpow hζ.ne']
    have hi := (iSup_le_iff.mp (iSup_le_iff.mp h ⟨x,hx⟩) ⟨y,hy⟩)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) ζ)).mp
      (ENNReal.ofReal_le_coe.mp hi)
  · intro h
    refine iSup_le fun x => iSup_le fun y => ENNReal.ofReal_le_coe.mpr ?_
    rcases eq_or_ne (x:ℝ) (y:ℝ) with he|hne
    · simp [he]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) ζ)).mpr
      (h _ x.property _ y.property)

end Unified.Shift
