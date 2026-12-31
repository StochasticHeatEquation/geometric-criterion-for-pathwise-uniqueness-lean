import MPCutRead
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP.Shared
open OrderChain.Rank (H)
open Refinement Refinement.Cross
open AnyRank.MP
set_option maxHeartbeats 1200000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R} {σ : Ω → ℝ≥0}
  {c k : Fin R.width → Time P} {v : Ω → H}

lemma loss_zero (x y : H) (h : x = y ∨ x = 0) : loss x y = 0 := by
  rcases h with h|h
  · rw [h,loss,max_eq_right]
    nlinarith [sq_nonneg ‖y‖]
  rw [h,loss,norm_zero,max_eq_right]
  nlinarith [sq_nonneg ‖y‖]

lemma cut_point {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (x y : ℕ → H) (z w : H) (r a : ℝ)
    (hc : ∀ n, Cut (x n) (y n) r a (ε n))
    (hk : w = if r ≤ a then z else 0) :
    (∀ n, ‖x n - w‖ ≤ ‖y n - w‖) ∧
    Tendsto (fun n => loss (x n - w) ((y n - w) - (z - w))) atTop (𝓝 0) := by
  by_cases hr : r ≤ a
  · rw [if_pos hr] at hk
    subst w
    refine ⟨fun n => by rw [(hc n).2.1 hr], tendsto_const_nhds.congr' ?_⟩
    filter_upwards with n
    exact (loss_zero _ _ (.inl (by rw [(hc n).2.1 hr,sub_self,sub_zero]))).symm
  rw [if_neg hr] at hk
  subst w
  constructor
  · intro n
    rcases (hc n).1 with h|h <;> simp [h]
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hr)))] with n hn
  exact (loss_zero _ _ (.inr (by rw [(hc n).2.2 (by linarith),sub_zero]))).symm

lemma read_diff (x y : Time P) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, (x-y) r ω = x r ω - y r ω := by
  filter_upwards [Lp.coeFn_sub x y] with r hr
  rw [hr,Pi.sub_apply]
  exact Lp.coeFn_sub (x r) (y r)

theorem cut_limit {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (x y : ℕ → Time P) (z w : Time P)
    (hc : ∀ n, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, Cut (x n r ω) (y n r ω) r (σ ω) (ε n))
    (hk : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, w r ω = if r ≤ (σ ω:ℝ) then z r ω else 0)
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto x atTop (𝓝 w) := by
  let X := fun n => x n - w
  let Y := fun n => y n - w
  let Z := z - w
  have hp : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      (∀ n, ‖X n r ω‖ ≤ ‖Y n r ω‖) ∧
      Tendsto (fun n => loss (X n r ω) (Y n r ω - Z r ω)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hc,hk,ae_all_iff.mpr fun n => read_diff (x n) w,
      ae_all_iff.mpr fun n => read_diff (y n) w,read_diff z w] with r hr hw hx hy' hz
    filter_upwards [ae_all_iff.mpr hr,hw,ae_all_iff.mpr hx,ae_all_iff.mpr hy',hz]
      with ω hω h₁ h₂ h₃ h₄
    unfold X Y Z
    simp only [h₂,h₃,h₄]
    exact cut_point he (fun n => x n r ω) (fun n => y n r ω) (z r ω) (w r ω) r (σ ω) hω h₁
  have hl : Tendsto (fun n => loss (X n) (Y n - Z)) atTop (𝓝 0) := by
    apply lift_loss
    · filter_upwards [hp] with r hr n
      exact Lp.norm_le_norm_of_ae_le (hr.mono fun _ h => h.1 n)
    filter_upwards [hp] with r hr
    exact lift_loss (fun n => X n r) (fun n => Y n r) (Z r)
      (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)
  have hY : Tendsto (fun n => ‖Y n-Z‖^2) atTop (𝓝 0) := by
    simpa [Y,Z] using (((hy.sub_const w).sub_const (z-w)).norm.pow 2)
  have hi := hl.add (hY.const_mul 2)
  rw [mul_zero,add_zero] at hi
  have hX : Tendsto (fun n => ‖X n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (fun _ => sq_nonneg _)
      (fun _ => sub_le_iff_le_add.mp (le_max_left _ _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [X,dist_eq_norm] using hX.sqrt

#print axioms cut_limit
end AnyRank.MP.Shared
