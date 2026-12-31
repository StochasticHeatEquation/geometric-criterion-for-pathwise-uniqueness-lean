import ComparisonInputs

/-! Pure scalar end of the original off-box argument; constants are
uniform in both starts and all windows. -/
open Filter Set MeasureTheory CriticalGeometry SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18

theorem off_box_scalar {A B c : ℝ} (pA : 0 < A) (pB : 0 < B) (pc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      (∀ Z Y E : ℝ, 0 ≤ Z → 0 ≤ Y → Z ≤ c*Y →
        E ≤ A * (Z^(1/2048:ℝ) * Y^(2047/2048:ℝ)) →
        E ≤ B * (1+Z)^(-10:ℝ) →
        E ≤ C * (Y^(1/4:ℝ) * (1+Z)^(-8:ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        ∀ Z Y E : ℝ, 0 ≤ Z → 0 ≤ Y →
          E ≤ A * (Z^(1/2048:ℝ) * Y^(2047/2048:ℝ)) →
          E ≤ B * (1+Z)^(-10:ℝ) →
          (Z < 1/L ∨ L < Y) →
          E ≤ ε * (Y^(1/4:ℝ) * (1+Z)^(-8:ℝ)) := by
  let C := A*c^(1/2048:ℝ)*(1+c)^8 + B
  have CP : 0 < C := by unfold C; positivity
  refine ⟨C,CP,?_,?_⟩
  · intro Z Y E hz hy hzy sm lg
    have hp : 0 < 1+Z := by linarith
    by_cases hY : Y ≤ 1
    · have hZ : Z ≤ c := hzy.trans (mul_le_of_le_one_right pc.le hY)
      have hpow := Real.rpow_le_rpow hz hzy (by norm_num : (0:ℝ) ≤ 1/2048)
      rw [Real.mul_rpow pc.le hy] at hpow
      have hlin : E ≤ A*c^(1/2048:ℝ)*Y := by
        calc
          E ≤ A * (Z^(1/2048:ℝ) * Y^(2047/2048:ℝ)) := sm
          _ ≤ A * ((c^(1/2048:ℝ)*Y^(1/2048:ℝ))*Y^(2047/2048:ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) pA.le
          _ = A*c^(1/2048:ℝ)*Y := by
            rw [mul_assoc (c^(1/2048:ℝ)),← Real.rpow_add' hy (by norm_num : (1/2048:ℝ)+(2047/2048:ℝ) ≠ 0),
              show (1/2048:ℝ)+(2047/2048:ℝ)=1 by norm_num,Real.rpow_one]
            ring
      have hYY : Y ≤ Y^(1/4:ℝ) := Real.self_le_rpow_of_le_one hy hY (by norm_num)
      have hW : 1 ≤ (1+c)^8 * (1+Z)^(-8:ℝ) := by
        rw [Real.rpow_neg hp.le, Real.rpow_ofNat, ← div_eq_mul_inv]
        have hpow8 : (1+Z)^8 ≤ (1+c)^8 :=
          pow_le_pow_left₀ hp.le (show 1+Z ≤ 1+c by linarith) 8
        exact (one_le_div (by positivity)).mpr hpow8
      calc
        E ≤ A*c^(1/2048:ℝ)*Y := hlin
        _ ≤ A*c^(1/2048:ℝ)*Y^(1/4:ℝ) := mul_le_mul_of_nonneg_left hYY (by positivity)
        _ ≤ (A*c^(1/2048:ℝ)*Y^(1/4:ℝ))*((1+c)^8*(1+Z)^(-8:ℝ)) :=
          le_mul_of_one_le_right (by positivity) hW
        _ = (A*c^(1/2048:ℝ)*(1+c)^8)*(Y^(1/4:ℝ)*(1+Z)^(-8:ℝ)) := by ring
        _ ≤ C*(Y^(1/4:ℝ)*(1+Z)^(-8:ℝ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pB.le) (by positivity)
    · have hYY : 1 ≤ Y^(1/4:ℝ) := Real.one_le_rpow (le_of_lt (lt_of_not_ge hY)) (by norm_num)
      have hZ := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+Z by linarith) (by norm_num : (-10:ℝ) ≤ -8)
      calc
        E ≤ B*(1+Z)^(-10:ℝ) := lg
        _ ≤ B*(1+Z)^(-8:ℝ) := mul_le_mul_of_nonneg_left hZ pB.le
        _ ≤ B*(Y^(1/4:ℝ)*(1+Z)^(-8:ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hYY) pB.le
        _ ≤ C*(Y^(1/4:ℝ)*(1+Z)^(-8:ℝ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · intro ε he
    obtain ⟨L₀,hL₀,h⟩ := mixedTail pA pB he
    refine ⟨L₀,hL₀,?_⟩
    intro L hL Z Y E hz hy sm lg off
    apply h Z Y E hz hy sm lg
    rintro ⟨z,y⟩
    rcases off with l|u
    · have he : 1/L ≤ 1/L₀ := one_div_le_one_div_of_le hL₀ hL
      linarith
    · linarith

end Unified.Local18
#print axioms Unified.Local18.off_box_scalar
