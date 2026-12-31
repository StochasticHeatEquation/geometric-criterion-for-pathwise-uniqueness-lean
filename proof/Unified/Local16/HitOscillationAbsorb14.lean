import Unified.Local16.HitOscillationTail14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit

theorem absorb_four {W R : ℝ≥0∞} (hW : W ≠ ∞)
    (h : (1/2:ℝ≥0∞)*W ≤ R+(1/4:ℝ≥0∞)*W) : W ≤ 4*R := by
  by_cases hR : R = ∞
  · simp [hR]
  have hquarter : (1/4:ℝ≥0∞)*W ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hW
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR,hquarter⟩) h
  rw [ENNReal.toReal_add hR hquarter,ENNReal.toReal_mul,ENNReal.toReal_mul] at h'
  simp only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h'
  have hw : W.toReal ≤ 4*R.toReal := by linarith
  apply (ENNReal.toReal_le_toReal hW (ENNReal.mul_ne_top (by norm_num) hR)).mp
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using hw

/-- All leading hit costs are charged exactly once to Wκ; only the
specified remainder terms and oscillator contribution survive. -/
theorem absorb_hit_cost {W O q K cLow cHigh misc lowErr badErr : ℝ≥0∞}
    (hW : W ≠ ∞) (hq : q ≤ 1) (hK : K*q ≤ W)
    (hLead : cLow + 2*cHigh ≤ (1/4:ℝ≥0∞)*K)
    (h : (1/2:ℝ≥0∞)*W ≤ O+cLow*q+lowErr+badErr+(2*(cHigh+misc))*q) :
    W ≤ 4*O + 8*misc + 4*lowErr + 4*badErr := by
  have hc : (cLow+2*cHigh)*q ≤ (1/4:ℝ≥0∞)*W := by
    refine (mul_le_mul_left hLead q).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hK _
  have hr : (2*misc)*q ≤ 2*misc := mul_le_of_le_one_right' hq
  have h' : (1/2:ℝ≥0∞)*W ≤ (O+2*misc+lowErr+badErr)+(1/4:ℝ≥0∞)*W := by
    refine h.trans ?_
    calc
      _ = (O+lowErr+badErr)+((cLow+2*cHigh)*q+(2*misc)*q) := by
        rw [mul_add,add_mul,add_mul]
        ac_rfl
      _ ≤ (O+lowErr+badErr)+((1/4:ℝ≥0∞)*W+2*misc) :=
        add_le_add_right (add_le_add hc hr) _
      _ = _ := by ac_rfl
  refine (absorb_four hW h').trans_eq ?_
  rw [mul_add,mul_add,mul_add,← mul_assoc]
  norm_num

theorem leading_coeff_le {A C0 C1 η g : ℝ} (hA : 4*(C0+2*C1) ≤ A)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hg : 0 ≤ g) :
    ENNReal.ofReal (C0*η^2*g) + 2*ENNReal.ofReal (C1*η*g) ≤
      (1/4:ℝ≥0∞)*ENNReal.ofReal (A*η*g) := by
  have h0 : 0 ≤ C0*η^2*g := by positivity
  have hη2 : η^2 ≤ η := by nlinarith
  have hL : C0*η^2*g+2*(C1*η*g) ≤ (1/4:ℝ)*(A*η*g) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hC0) hg
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hη0) hg
    linarith
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
    show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by
      norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)],
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add h0 (by positivity),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  exact ENNReal.ofReal_le_ofReal hL

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.absorb_hit_cost
#print axioms SHEG14.FirstHit.leading_coeff_le
