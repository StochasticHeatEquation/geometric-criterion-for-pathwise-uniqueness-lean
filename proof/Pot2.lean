import CertTailNormV5
import PaperSquares
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace CertAnalytic
set_option maxHeartbeats 900000
variable {l : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
def pot (l : ℝ) (μ : Measure ℝ) (x : ℝ) := ∫ t, K l t x ∂μ
def dk (l x t : ℝ) := if x < t then l*K l t x else -l*K l t x

theorem K_int (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t => K l t x) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold K; fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,K,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))

theorem prod_sq (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ => K l p.2 p.1 ^ 2) (volume.prod μ) := by
  apply (integrable_prod_iff' (by unfold K; fun_prop)).mpr
  refine ⟨Eventually.of_forall (kernel_sq hl), ?_⟩
  refine (integrable_const (∫ x : ℝ, exp (-l*|x|)^2)).congr ?_
  filter_upwards with t
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact (integral_sub_right_eq_self (μ := volume) (fun x => exp (-l*|x|)^2) t).symm

theorem dk_eq {x t : ℝ} (h : x ≠ t) : dk l x t = deriv (K l t) x := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [dk,ite_eq_left h,kernel_left h]
  · rw [dk,ite_eq_right h.not_gt,kernel_right h]

theorem pot_diff (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    Integrable (dk l x) μ ∧ HasDerivAt (pot l μ) (∫ t, dk l x t ∂μ) x := by
  have hd : Measurable (dk l x) := by
    unfold dk K
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := fun x t => K l t x)
    (bound := fun _ => l) (s := univ) univ_mem
    (Eventually.of_forall fun y => (K_int hl μ y).aestronglyMeasurable)
    (K_int hl μ x) hd.aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards with t
    have e : Real.nnabs l = ⟨l,hl.le⟩ := by ext; exact abs_of_pos hl
    rw [e]
    exact (kernel_lip hl t).lipschitzOnWith
  · filter_upwards [μ.ae_ne x] with t ht
    rw [dk_eq (Ne.symm ht)]
    apply DifferentiableAt.hasDerivAt
    apply differentiableAt_of_deriv_ne_zero
    rw [← dk_eq (Ne.symm ht)]
    unfold dk K
    split <;> exact mul_ne_zero (by linarith) (exp_pos _).ne'

theorem avg_lp {g : ℝ → ℝ → ℝ} (hi : Integrable (fun p : ℝ × ℝ => g p.1 p.2 ^ 2) (volume.prod μ))
    (hm : AEStronglyMeasurable (fun x => ∫ t, g x t ∂μ) volume)
    (hg : ∀ x, Integrable (g x) μ) :
    MemLp (fun x => ∫ t, g x t ∂μ) 2 volume := by
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine hi.integral_prod_left.mono' (hm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with x hx
  let b := ∫ t, g x t ∂μ
  have H := integral_mono ((hg x).const_mul (2*b) |>.sub (integrable_const (b^2))) hx
    (fun t => by change 2*b*g x t - b^2 ≤ g x t ^ 2; nlinarith [sq_nonneg (g x t-b)])
  simp only [Pi.sub_apply] at H
  rw [integral_sub ((hg x).const_mul (2*b)) (integrable_const _),integral_const_mul] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  unfold b at H
  linarith

theorem dk_prod (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ => dk l p.1 p.2 ^ 2) (volume.prod μ) := by
  refine ((prod_sq hl μ).const_mul (l^2)).congr (Eventually.of_forall fun p => ?_)
  dsimp only [dk]
  split <;> ring

theorem pot_HOne (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    HOne (pot l μ) := by
  have hd := pot_diff hl μ
  have hc : LipschitzWith ⟨l,hl.le⟩ (pot l μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold pot
    rw [dist_eq_norm,← integral_sub (K_int hl μ x) (K_int hl μ y)]
    apply le_trans (norm_integral_le_integral_norm _)
    have hi := integral_mono ((K_int hl μ x).sub (K_int hl μ y)).norm
      (integrable_const (l * dist x y)) (fun t => by
        change ‖K l t x - K l t y‖ ≤ l * dist x y
        rw [← dist_eq_norm]
        exact (kernel_lip hl t).dist_le_mul x y)
    change _ ≤ l * dist x y
    simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hi
  refine ⟨fun a b => hc.lipschitzOnWith.absolutelyContinuousOnInterval,
    avg_lp (g := fun x t => K l t x) (prod_sq hl μ) hc.continuous.aestronglyMeasurable
      (K_int hl μ), ?_⟩
  have e : deriv (pot l μ) = fun x => ∫ t, dk l x t ∂μ := funext fun x => (hd x).2.deriv
  rw [e]
  exact avg_lp (g := dk l) (dk_prod hl μ) (by rw [← e]; exact (measurable_deriv _).aestronglyMeasurable)
    (fun x => (hd x).1)
end CertAnalytic
