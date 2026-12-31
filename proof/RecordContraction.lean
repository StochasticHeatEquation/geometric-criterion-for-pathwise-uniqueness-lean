import CellIterate

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {X Y Z J K : ℝ≥0 → Ω → sites n → ℝ}
    {T η : ℝ}

theorem layer_half (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hη : 0 ≤ η) (hm : dampCost T η * (2 * (γ * ξ ^ (γ-1))^2) < 1/4)
    (d : AllDriven W μ (burn T ξ γ (cellField X)) X J)
    (a : MemLp (frame T (cellField X)) 2 (planeNoise P))
    (p : LayerRead W T (whiteModel hn hξ hg hg') Y)
    (e : AllDriven W μ (burn T ξ γ (cellField Y)) Z K) :
    energy P η (frame T (cellField Z) - frame T (cellField X)) ≤
      (1/4) * energy P η (frame T (cellField Y) - frame T (cellField X)) := by
  have q := layer_next hn ht hξ hg hg' p e
  have mp := burn_meas T ξ γ p.pred
  have mq := burn_meas T ξ γ (d.toDriven.predict hn)
  have cb := diff_confined (burn_confined T ξ γ (cellField Y)) (burn_confined T ξ γ (cellField X))
  have ib := (burn_L2 hξ hg hg' p.mem).sub (burn_L2 hξ hg hg' a)
  have co := response_cost (W := W) (μ := μ) hn ht hη (mp.sub mq) cb ib
    (diff_confined (frame_confined _ _) (frame_confined _ _)) (q.mem.sub a)
    (fun _ hp => e.grid hn mp (burn_confined _ _ _ _) hp)
    (fun _ hp => d.grid hn mq (burn_confined _ _ _ _) hp)
  have k := feedback_cost hη (diff_confined (frame_confined _ _) (frame_confined _ _))
    (p.mem.sub a) cb ib (burn_lip hξ hg hg' T _ _)
  refine (co.trans (mul_le_mul_of_nonneg_left k (dampCost_nonneg T η))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm.le (energy_nn _ _ _)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem field_approx (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (d : AllDriven W μ (burn T ξ γ (cellField X)) X J)
    (a : MemLp (frame T (cellField X)) 2 (planeNoise P)) :
    ∃ Y : ℕ → ℝ≥0 → Ω → sites n → ℝ, (∀ k, LayerRead W T (whiteModel hn hξ hg hg') (Y k)) ∧
      Tendsto (fun k => ∫ z, (burn T ξ γ (cellField (Y k)) z -
        burn T ξ γ (cellField X) z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  have hh := (dampCost_limit ht).mul_const (2 * (γ * ξ ^ (γ-1))^2)
  rw [zero_mul] at hh
  obtain ⟨η,hη,hm⟩ := ((eventually_ge_atTop 0).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  let A (U : ℝ≥0 → Ω → sites n → ℝ) := frame T (cellField U) - frame T (cellField X)
  have h (k : ℕ) : ∃ Y : ℝ≥0 → Ω → sites n → ℝ,
      LayerRead W T (whiteModel hn hξ hg hg') Y ∧
        energy P η (A Y) ≤ (1/4)^k * energy P η (A 0) := by
    induction k with
    | zero => exact ⟨0,layer_zero W T _,by simp⟩
    | succ k ih =>
      obtain ⟨Y,p,hp⟩ := ih
      obtain ⟨Z,K,e⟩ := next_exists μ hn hξ hg hg' p
      refine ⟨Z,layer_next hn ht hξ hg hg' p e,
        (layer_half hn ht hξ hg hg' hη hm d a p e).trans ?_⟩
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)
  choose Y p hp using h
  refine ⟨Y,p,burn_limit (v := fun k => cellField (Y k)) hξ hg hg' a (fun k => (p k).mem) ?_⟩
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_const (energy P η (A 0))).div_const (weight η T)
  rw [zero_mul,zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun k => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
  apply (le_div_iff₀' (weight_pos η T)).mpr
  have h' := (energy_lower ((p k).mem.sub a)
    (diff_confined (frame_confined _ _) (frame_confined _ _)) hη).trans (hp k)
  simpa only [energy,weight,zero_mul,neg_zero,Real.exp_zero,one_mul,Pi.sub_apply] using h'

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.layer_half
#print axioms Unified.Theory12.DC30.layer_half
#check Unified.Theory12.DC30.field_approx
#print axioms Unified.Theory12.DC30.field_approx
