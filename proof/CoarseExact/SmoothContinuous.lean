import CoarseExact.SmoothWeight
import CoarseExact.SmoothCutoff

open MeasureTheory Real Set Filter Topology
open scoped Topology ContDiff
noncomputable section
namespace Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1500000

variable {ε K e R : ℝ}

theorem H1_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (H1 ε R) := by
  have he : deriv (H ε R) = H1 ε R := funext fun y => (H_deriv hε y).deriv
  rw [← he]
  exact ((H_smooth hε).of_le (show ∞+1 ≤ ∞ by simp)).deriv'

theorem H2_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (H2 ε R) := by
  have he : deriv (H1 ε R) = H2 ε R := funext fun y => (H1_deriv hε y).deriv
  rw [← he]
  exact ((H1_smooth hε).of_le (show ∞+1 ≤ ∞ by simp)).deriv'

def positiveStrip : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)

theorem W_cont (hε : 0 < ε) : ContinuousOn (Function.uncurry (W ε K e R)) positiveStrip := by
  have hs : ContinuousOn (fun z : ℝ × ℝ => z.1) positiveStrip := continuous_fst.continuousOn
  have hp (z : ℝ × ℝ) (hz : z ∈ positiveStrip) : 0 < z.1 := hz.1
  have hH : ContinuousOn (fun z : ℝ × ℝ => H ε R z.2) positiveStrip :=
    ((H_smooth hε).continuous.comp continuous_snd).continuousOn
  have hpow := hs.rpow_const (p:=-e) (fun z hz => Or.inl (hp z hz).ne')
  have hdiv := hH.neg.div (continuousOn_const.mul hs) (fun z hz =>
    mul_ne_zero (by norm_num : (4:ℝ)≠0) (hp z hz).ne')
  exact (continuousOn_const.mul hpow).mul (Real.continuous_exp.comp_continuousOn hdiv)

theorem Wy_cont (hε : 0 < ε) : ContinuousOn (Function.uncurry (Wy ε K e R)) positiveStrip := by
  have hs : ContinuousOn (fun z : ℝ × ℝ => z.1) positiveStrip := continuous_fst.continuousOn
  have hp (z : ℝ × ℝ) (hz : z ∈ positiveStrip) : 0 < z.1 := hz.1
  have hH1 : ContinuousOn (fun z : ℝ × ℝ => H1 ε R z.2) positiveStrip :=
    ((H1_smooth hε).continuous.comp continuous_snd).continuousOn
  exact (hH1.neg.div (continuousOn_const.mul hs) (fun z hz =>
    mul_ne_zero (by norm_num : (4:ℝ)≠0) (hp z hz).ne')).mul (W_cont hε)

theorem Wyy_cont (hε : 0 < ε) : ContinuousOn (Function.uncurry (Wyy ε K e R)) positiveStrip := by
  have hs : ContinuousOn (fun z : ℝ × ℝ => z.1) positiveStrip := continuous_fst.continuousOn
  have hp (z : ℝ × ℝ) (hz : z ∈ positiveStrip) : 0 < z.1 := hz.1
  have hH1 : ContinuousOn (fun z : ℝ × ℝ => H1 ε R z.2) positiveStrip :=
    ((H1_smooth hε).continuous.comp continuous_snd).continuousOn
  have hH2 : ContinuousOn (fun z : ℝ × ℝ => H2 ε R z.2) positiveStrip :=
    ((H2_smooth hε).continuous.comp continuous_snd).continuousOn
  have hdiv1 := (hH1.pow 2).div (continuousOn_const.mul (hs.pow 2))
    (fun z hz => mul_ne_zero (by norm_num : (16:ℝ)≠0) (pow_ne_zero 2 (hp z hz).ne'))
  have hdiv2 := hH2.div (continuousOn_const.mul hs) (fun z hz =>
    mul_ne_zero (by norm_num : (4:ℝ)≠0) (hp z hz).ne')
  exact (hdiv1.sub hdiv2).mul (W_cont hε)

theorem Ws_cont (hε : 0 < ε) : ContinuousOn (Function.uncurry (Ws ε K e R)) positiveStrip := by
  have hs : ContinuousOn (fun z : ℝ × ℝ => z.1) positiveStrip := continuous_fst.continuousOn
  have hp (z : ℝ × ℝ) (hz : z ∈ positiveStrip) : 0 < z.1 := hz.1
  have hH : ContinuousOn (fun z : ℝ × ℝ => H ε R z.2) positiveStrip :=
    ((H_smooth hε).continuous.comp continuous_snd).continuousOn
  have hdiv1 : ContinuousOn (fun z : ℝ × ℝ => -e/z.1) positiveStrip :=
    continuousOn_const.div hs (fun z hz => (hp z hz).ne')
  have hdiv2 := hH.div (continuousOn_const.mul (hs.pow 2))
    (fun z hz => mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 (hp z hz).ne'))
  exact (hdiv1.add hdiv2).mul (W_cont hε)

theorem W_meas (hε : 0 < ε) : Measurable (Function.uncurry (W ε K e R)) := by
  have hH : Measurable (fun z : ℝ × ℝ => H ε R z.2) :=
    (H_smooth hε).continuous.measurable.comp measurable_snd
  change Measurable (fun z : ℝ × ℝ => W ε K e R z.1 z.2)
  unfold W
  fun_prop

theorem Wy_meas (hε : 0 < ε) : Measurable (Function.uncurry (Wy ε K e R)) := by
  have hH1 : Measurable (fun z : ℝ × ℝ => H1 ε R z.2) :=
    (H1_smooth hε).continuous.measurable.comp measurable_snd
  have hW : Measurable (fun z : ℝ × ℝ => W ε K e R z.1 z.2) := W_meas hε
  change Measurable (fun z : ℝ × ℝ => Wy ε K e R z.1 z.2)
  unfold Wy
  fun_prop

theorem Wyy_meas (hε : 0 < ε) : Measurable (Function.uncurry (Wyy ε K e R)) := by
  have hH1 : Measurable (fun z : ℝ × ℝ => H1 ε R z.2) :=
    (H1_smooth hε).continuous.measurable.comp measurable_snd
  have hH2 : Measurable (fun z : ℝ × ℝ => H2 ε R z.2) :=
    (H2_smooth hε).continuous.measurable.comp measurable_snd
  have hW : Measurable (fun z : ℝ × ℝ => W ε K e R z.1 z.2) := W_meas hε
  change Measurable (fun z : ℝ × ℝ => Wyy ε K e R z.1 z.2)
  unfold Wyy
  fun_prop

theorem Ws_meas (hε : 0 < ε) : Measurable (Function.uncurry (Ws ε K e R)) := by
  have hH : Measurable (fun z : ℝ × ℝ => H ε R z.2) :=
    (H_smooth hε).continuous.measurable.comp measurable_snd
  have hW : Measurable (fun z : ℝ × ℝ => W ε K e R z.1 z.2) := W_meas hε
  change Measurable (fun z : ℝ × ℝ => Ws ε K e R z.1 z.2)
  unfold Ws
  fun_prop

end Unified.Laplace30.Coarse.Smooth
#print axioms Unified.Laplace30.Coarse.Smooth.W_cont
#print axioms Unified.Laplace30.Coarse.Smooth.Wyy_cont
#print axioms Unified.Laplace30.Coarse.Smooth.Ws_cont
#print axioms Unified.Laplace30.Coarse.Smooth.W_meas
#print axioms Unified.Laplace30.Coarse.Smooth.Wyy_meas
#print axioms Unified.Laplace30.Coarse.Smooth.Ws_meas
