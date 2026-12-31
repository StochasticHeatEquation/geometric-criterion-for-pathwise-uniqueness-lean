import CoarseExact.SmoothContinuous
import DotL11Split

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse Unified.Clock
open scoped NNReal ContDiff Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
open Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1800000

def smoothF (K e R : ℝ) (n : ℕ) (s y : ℝ) := test n y * W (eps n) K e R s y
def smoothLap (K e R : ℝ) (n : ℕ) (s y : ℝ) :=
  deriv (deriv (test n)) y * W (eps n) K e R s y +
  deriv (test n) y * Wy (eps n) K e R s y +
  (deriv (test n) y * Wy (eps n) K e R s y + test n y * Wyy (eps n) K e R s y)
def smoothQ (K e R : ℝ) (n : ℕ) (s y : ℝ) :=
  test n y * Ws (eps n) K e R s y - (1/2:ℝ)*smoothLap K e R n s y

variable {K e R δ : ℝ} {T : ℝ≥0}

theorem smoothF_meas (n : ℕ) : Measurable (Function.uncurry (smoothF K e R n)) := by
  have hf : Measurable (fun z : ℝ×ℝ => test n z.2) :=
    (test_smooth n).1.continuous.measurable.comp measurable_snd
  exact hf.mul (W_meas (eps_pos n))

theorem smoothQ_meas (n : ℕ) : Measurable (Function.uncurry (smoothQ K e R n)) := by
  have h0 := (test_smooth n).1
  have h1 := (h0.of_le (show ∞+1≤∞ by simp)).deriv'
  have h2 := (h1.of_le (show ∞+1≤∞ by simp)).deriv'
  have hm0 : Measurable (fun z : ℝ×ℝ => test n z.2) := h0.continuous.measurable.comp measurable_snd
  have hm1 : Measurable (fun z : ℝ×ℝ => deriv (test n) z.2) := h1.continuous.measurable.comp measurable_snd
  have hm2 : Measurable (fun z : ℝ×ℝ => deriv (deriv (test n)) z.2) := h2.continuous.measurable.comp measurable_snd
  have hW : Measurable (fun z : ℝ×ℝ => W (eps n) K e R z.1 z.2) := W_meas (eps_pos n)
  have hWy : Measurable (fun z : ℝ×ℝ => Wy (eps n) K e R z.1 z.2) := Wy_meas (eps_pos n)
  have hWyy : Measurable (fun z : ℝ×ℝ => Wyy (eps n) K e R z.1 z.2) := Wyy_meas (eps_pos n)
  have hWs : Measurable (fun z : ℝ×ℝ => Ws (eps n) K e R z.1 z.2) := Ws_meas (eps_pos n)
  change Measurable (fun z : ℝ×ℝ => smoothQ K e R n z.1 z.2)
  unfold smoothQ smoothLap
  fun_prop

theorem smoothF_limit (hR : 0 < R) (s y : ℝ) :
    Tendsto (fun n => smoothF K e R n s y) atTop (𝓝 (V K e R s y)) := by
  apply (W_limit (K:=K) (e:=e) hR s y).congr'
  filter_upwards [cutoff_eventual y] with n hn
  simp [smoothF,hn.1]

theorem smoothQ_limit (hR : 0 < R) (hs : 0 < s) (hy : |y| ≠ R) :
    Tendsto (fun n => smoothQ K e R n s y) atTop (𝓝 (heat K e R s y)) := by
  have hh : Vs K e R s y - (1/2:ℝ)*Vyy K e R s y = heat K e R s y := by
    unfold Vs Vyy heat
    ring
  rw [← hh]
  apply ((Ws_limit (K:=K) (e:=e) hR s y).sub
    ((Wyy_limit (K:=K) (e:=e) hR hs hy).const_mul (1/2:ℝ))).congr'
  filter_upwards [cutoff_eventual y] with n hn
  simp [smoothQ,smoothLap,hn.1,hn.2.1,hn.2.2]

/-- Common bound on each unsmoothed-in-space Gaussian approximant, uniform
in the approximation index, spatial coordinate and all s≥δ. -/
theorem smooth_uniform (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n s y, δ ≤ s →
      ‖W (eps n) K e R s y‖ ≤ A ∧ ‖Wy (eps n) K e R s y‖ ≤ A ∧
      ‖Wyy (eps n) K e R s y‖ ≤ A ∧ ‖Ws (eps n) K e R s y‖ ≤ A := by
  let A0 := K*δ^(-e)
  let A := A0+(A0/(4*δ)+8*A0)+4*A0/δ+(e+1)*A0/δ
  have hA0 : 0 ≤ A0 := by unfold A0; positivity
  have h1 : 0 ≤ A0/(4*δ)+8*A0 := by positivity
  have h2 : 0 ≤ 4*A0/δ := by positivity
  have h3 : 0 ≤ (e+1)*A0/δ := by positivity
  refine ⟨A,by dsimp [A]; positivity,fun n s y hs => ?_⟩
  obtain ⟨hw,hy,hyy,ht⟩ := W_uniform (R:=R) (y:=y) (eps_pos n) hk he hd hs
  exact ⟨hw.trans (by dsimp [A]; linarith),hy.trans (by dsimp [A]; linarith),
    hyy.trans (by dsimp [A]; linarith),ht.trans (by dsimp [A]; linarith)⟩

theorem smooth_lap_bound {A B : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    {n : ℕ} {s y : ℝ}
    (hu : ‖W (eps n) K e R s y‖ ≤ A ∧ ‖Wy (eps n) K e R s y‖ ≤ A ∧
      ‖Wyy (eps n) K e R s y‖ ≤ A ∧ ‖Ws (eps n) K e R s y‖ ≤ A)
    (hc : ‖test n y‖ ≤ 1 ∧ ‖deriv (test n) y‖ ≤ B ∧ ‖deriv (deriv (test n)) y‖ ≤ B) :
    ‖smoothLap K e R n s y‖ ≤ B*A+B*A+(B*A+A) := by
  obtain ⟨hw,hy,hyy,ht⟩ := hu
  have h0 : 0 ≤ B := zero_le_one.trans hb
  unfold smoothLap
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)) |>.trans ?_
  simp only [norm_mul]
  exact add_le_add (add_le_add
    (mul_le_mul hc.2.2 hw (norm_nonneg _) h0)
    (mul_le_mul hc.2.1 hy (norm_nonneg _) h0))
    (add_le_add (mul_le_mul hc.2.1 hy (norm_nonneg _) h0)
      (by simpa only [one_mul] using mul_le_mul hc.1 hyy (norm_nonneg _) zero_le_one))

theorem actual_profiles (T : ℝ≥0) (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) :
    ∃ C A : ℝ, 0 ≤ A ∧
      Profiles K e R δ T (smoothF K e R) (smoothQ K e R) C ∧
      ∀ n s y, δ ≤ s →
        ‖W (eps n) K e R s y‖ ≤ A ∧ ‖Wy (eps n) K e R s y‖ ≤ A ∧
        ‖Wyy (eps n) K e R s y‖ ≤ A ∧ ‖Ws (eps n) K e R s y‖ ≤ A := by
  obtain ⟨A,ha,hu⟩ := smooth_uniform (R:=R) hk he hd
  obtain ⟨B,hB,hb⟩ := cutoff_uniform
  let C := (3*B+3)*A
  refine ⟨C,A,ha,?_,hu⟩
  refine ⟨smoothF_meas,smoothQ_meas,?_,?_,?_,?_⟩
  · intro n s hs y
    have h := (hu n s y hs.1).1
    rw [smoothF,norm_mul]
    exact ((mul_le_mul (hb n y).1 h (norm_nonneg _) zero_le_one).trans_eq (one_mul A)).trans
      (by dsimp [C]; nlinarith)
  · intro n s hs y
    have hh := hu n s y hs.1
    have h0 : ‖test n y * Ws (eps n) K e R s y‖ ≤ A := by
      rw [norm_mul]
      exact (mul_le_mul (hb n y).1 hh.2.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul A)
    have hl := smooth_lap_bound ha hB hh (hb n y)
    have hq : ‖(1/2:ℝ)*smoothLap K e R n s y‖ ≤ (1/2:ℝ)*(B*A+B*A+(B*A+A)) := by
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      exact mul_le_mul_of_nonneg_left hl (by norm_num)
    unfold smoothQ
    refine (norm_sub_le _ _).trans ((add_le_add h0 hq).trans ?_)
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) ha]
  · intro s hs y
    exact smoothF_limit hR s y
  · intro s hs
    filter_upwards [no_join_mass R] with y hy
    exact smoothQ_limit hR (hd.trans_le hs.1) hy

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.actual_profiles
