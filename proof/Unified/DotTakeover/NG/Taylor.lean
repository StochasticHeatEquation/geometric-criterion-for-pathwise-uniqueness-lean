import Unified.DotTakeover.NG.Mesh
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

abbrev Vec (d : ℕ) := Fin d → ℝ

set_option maxHeartbeats 1400000
variable {d : ℕ} {φ : Vec d → ℝ}

theorem first_cont (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (fderiv ℝ φ) :=
  h.fderiv_right le_rfl

theorem second_cont (h : ContDiff ℝ 2 φ) : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
  (first_cont h).continuous_fderiv one_ne_zero

theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec d → E} (h : Differentiable ℝ g) (x v : Vec d) (s : ℝ) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (fderiv ℝ g (x + s • v) v) s := by
  have hs : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  exact (h _).hasFDerivAt.comp_hasDerivAt s hs

def defect (φ : Vec d → ℝ) (x y v : Vec d) :=
  φ y - φ x - (fderiv ℝ φ x (y-x) + fderiv ℝ (fderiv ℝ φ) x v v / 2)

def size (x y v : Vec d) := ‖v‖ + ‖y - (x + v)‖

def Modulus (φ : Vec d → ℝ) (B η δ : ℝ) :=
  ∀ x z : Vec d, ‖x‖ ≤ B → ‖z - x‖ ≤ η →
    ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ δ ∧
    ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x‖ ≤ δ

theorem coarse (h : ContDiff ℝ 2 φ) (B η : ℝ) (hη : 0 ≤ η) :
    ∃ δ, 0 ≤ δ ∧ Modulus φ B η δ := by
  have hk := isCompact_closedBall (0 : Vec d) (B+η)
  obtain ⟨A,ha⟩ := hk.exists_bound_of_continuousOn
    (first_cont h).continuous.continuousOn
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ)) (second_cont h).continuousOn
  refine ⟨2*max |A| |C|,by positivity,fun x z hx hz => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : Vec d) (B+η) := by
    simpa using hx.trans (le_add_of_nonneg_right hη)
  have hz' : z ∈ Metric.closedBall (0 : Vec d) (B+η) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add z x).trans ((add_le_add hz hx).trans_eq (add_comm ..))
  rw [two_mul]
  exact ⟨(norm_sub_le ..).trans ((add_le_add (ha z hz') (ha x hx')).trans
    (add_le_add (le_max_of_le_left (le_abs_self _)) (le_max_of_le_left (le_abs_self _)))),
    (norm_sub_le ..).trans ((add_le_add (hc z hz') (hc x hx')).trans
    (add_le_add (le_max_of_le_right (le_abs_self _)) (le_max_of_le_right (le_abs_self _))))⟩

private theorem small_on_ball {E : Type*} [NormedAddCommGroup E] {g : Vec d → E}
    (hg : Continuous g) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a, 0 < a ∧ ∀ z ∈ Metric.closedBall (0 : Vec d) (B+1),
      ∀ x ∈ Metric.closedBall (0 : Vec d) (B+1), dist z x < a → ‖g z - g x‖ < δ := by
  simp_rw [← dist_eq_norm]
  exact Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg.continuousOn) δ hd

theorem fine_modulus (h : ContDiff ℝ 2 φ) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η, 0 < η ∧ Modulus φ B η δ := by
  obtain ⟨a,ha,ha'⟩ := small_on_ball (first_cont h).continuous B hd
  obtain ⟨b,hb,hb'⟩ := small_on_ball (g := fderiv ℝ (fderiv ℝ φ)) (second_cont h) B hd
  refine ⟨min 1 (min (a/2) (b/2)),by positivity,fun x z hx hz => ?_⟩
  rw [le_min_iff,le_min_iff] at hz
  have hx' : x ∈ Metric.closedBall (0 : Vec d) (B+1) := by
    simpa using hx.trans (le_add_of_nonneg_right zero_le_one)
  have hz' : z ∈ Metric.closedBall (0 : Vec d) (B+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add z x).trans ((add_le_add hz.1 hx).trans_eq (add_comm ..))
  exact ⟨(ha' z hz' x hx' (by rw [dist_eq_norm]; linarith [hz.2.1])).le,
    (hb' z hz' x hx' (by rw [dist_eq_norm]; linarith [hz.2.2])).le⟩

theorem taylor_bound (h : ContDiff ℝ 2 φ) {x y v : Vec d} {B η δ : ℝ}
    (hm : Modulus φ B η δ) (hx : ‖x‖ ≤ B) (hs : size x y v ≤ η) :
    |defect φ x y v| ≤ δ * (‖y - (x + v)‖ + ‖v‖^2) := by
  let w := y - (x+v)
  have h₁ := h.differentiable (by decide)
  have h₂ := (first_cont h).differentiable one_ne_zero
  have h' (s : ℝ) : HasDerivAt (fun r : ℝ => fderiv ℝ φ (x+r • v) v)
      (fderiv ℝ (fderiv ℝ φ) (x+s • v) v v) s := by
    simpa using (along h₂ x v s).clm_apply (hasDerivAt_const s v)
  obtain ⟨r,hr,er⟩ := second (along h₁ x v) h' 0 1
  obtain ⟨s,hs',es⟩ := first (along h₁ (x+v) w) 0 1
  simp only [zero_smul,one_smul,add_zero,sub_zero,mul_one,zero_add,one_pow] at er es
  have hy : x + v + w = y := add_sub_cancel ..
  rw [hy] at es
  have hlin := (hm x (x + v + s • w) hx (by
    rw [add_assoc,add_sub_cancel_left]
    apply le_trans (norm_add_le ..)
    refine le_trans (add_le_add le_rfl ?_) hs
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs'.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs'.2)).1
  have hquad := (hm x (x+r • v) hx (by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hs))).2
  let L := fderiv ℝ φ (x+v+s • w) - fderiv ℝ φ x
  let Q := fderiv ℝ (fderiv ℝ φ) (x+r • v) - fderiv ℝ (fderiv ℝ φ) x
  have e : defect φ x y v = L w + Q v v / 2 := by
    unfold defect L Q
    rw [show y-x = v+w by unfold w; abel,map_add]
    change _ = (fderiv ℝ φ (x+v+s • w) w - fderiv ℝ φ x w) +
      (fderiv ℝ (fderiv ℝ φ) (x+r • v) v v - fderiv ℝ (fderiv ℝ φ) x v v) / 2
    linarith
  have hl : |L w| ≤ δ * ‖w‖ :=
    (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
  have hq : |Q v v| ≤ δ * ‖v‖^2 := by
    rw [sq,← mul_assoc]
    exact ((Q v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right hquad (norm_nonneg _))) (norm_nonneg _))
  rw [e,mul_add]
  refine (abs_add_le ..).trans (add_le_add hl ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hq

theorem square_components (v : Vec d) : ‖v‖^2 ≤ ∑ i, (v i)^2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun i => (v i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Unified.NG
