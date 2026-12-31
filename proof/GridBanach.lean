import DrivenCost

/-! Closed feedback on the original white noise. We first construct the
additive driven process, solve in the discounted L² space, then replace
its integrand by the actual site process by equality in that space. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ} {T L : ℝ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B C : ℝ × Ω × ℝ → ℝ}
    {g : (ℝ≥0 → Ω → ℝ → ℝ) → ℝ≥0 → Ω → ℝ → ℝ}

theorem AllDriven.congr (d : AllDriven W μ B X J) (he : B =ᵐ[planeNoise P] C) :
    AllDriven W μ C X J := by
  refine ⟨⟨d.ad,d.cont,d.cad,d.cc,d.zero,d.eqn,?_⟩,d.full⟩
  intro i s
  refine reads_congr (d.noise i s) EventuallyEq.rfl ?_
  filter_upwards [he] with z hz
  simp only [tileIn,hz]

omit m in
theorem diff_confined (a : confined T B) (b : confined T C) : confined T (B-C) := by
  intro z hz
  simp [a z hz,b z hz]

structure Feedback (P : Measure Ω) (F : Filtration ℝ≥0 m) (T L : ℝ)
    (g : (ℝ≥0 → Ω → ℝ → ℝ) → ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  pred : ∀ {H}, PredictableField F H → PredictableField F (g H)
  mem : ∀ {H}, PredictableField F H → MemLp (frame T H) 2 (planeNoise P) →
    MemLp (zeroExtendField (g H)) 2 (planeNoise P)
  cf : ∀ H, confined T (zeroExtendField (g H))
  lip : ∀ H V z, (zeroExtendField (g H) z - zeroExtendField (g V) z)^2 ≤
    L * (frame T H z - frame T V z)^2

def Advance (W : WhiteNoise P F) (μ : Measure ℝ) (T : ℝ) (n : ℕ)
    (g : (ℝ≥0 → Ω → ℝ → ℝ) → ℝ≥0 → Ω → ℝ → ℝ) (H Y : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  PredictableField F H ∧ MemLp (frame T H) 2 (planeNoise P) ∧
    MemLp (frame T Y) 2 (planeNoise P) ∧
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, Y = cellField X ∧ AllDriven W μ (zeroExtendField (g H)) X J

theorem solve_grid [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 0 < n) (ht : 0 < T) (fb : Feedback P F T L g) :
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, AllDriven W μ (zeroExtendField (g (cellField X))) X J ∧
      MemLp (frame T (cellField X)) 2 (planeNoise P) := by
  have hh := (dampCost_limit ht).mul_const L
  rw [zero_mul] at hh
  obtain ⟨η,hη,hm⟩ := ((eventually_ge_atTop 0).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  have step (H) (p : PredictableField F H) (hi : MemLp (frame T H) 2 (planeNoise P)) :
      ∃ Y, PredictableField F Y ∧ MemLp (frame T Y) 2 (planeNoise P) ∧ Advance W μ T n g H Y := by
    obtain ⟨X,J,d⟩ := all_driven W μ n (fb.pred p) (fb.mem p hi)
    have q := d.toDriven.predict hn
    have i := response_mem hn ht (fb.pred p).measurable_zeroExtend (fb.cf H) (fb.mem p hi)
      (window_pred T q).measurable_zeroExtend (frame_confined T (cellField X))
      (W := W) (μ := μ) (fun _ hp => d.grid hn (fb.pred p).measurable_zeroExtend (fb.cf H) hp)
    exact ⟨_,q,i,p,hi,i,X,J,rfl,d⟩
  have half (H V Y Z) (a : Advance W μ T n g H Y) (b : Advance W μ T n g V Z) :
      energy P η (frame T Y - frame T Z) ≤ (1/4) * energy P η (frame T H - frame T V) := by
    obtain ⟨p,hi,yi,X,J,rfl,d⟩ := a
    obtain ⟨q,vi,zi,A,K,rfl,e⟩ := b
    have mp := (fb.pred p).measurable_zeroExtend
    have mq := (fb.pred q).measurable_zeroExtend
    have cb := diff_confined (fb.cf H) (fb.cf V)
    have ib := (fb.mem p hi).sub (fb.mem q vi)
    have co := response_cost (W := W) (μ := μ) hn ht hη (mp.sub mq) cb ib
      (diff_confined (frame_confined _ _) (frame_confined _ _)) (yi.sub zi)
      (fun _ hp => d.grid hn mp (fb.cf H) hp) (fun _ hp => e.grid hn mq (fb.cf V) hp)
    have k := feedback_cost hη (diff_confined (frame_confined _ _) (frame_confined _ _))
      (hi.sub vi) cb ib (fb.lip H V)
    refine (co.trans (mul_le_mul_of_nonneg_left k (dampCost_nonneg T η))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm.le (integral_nonneg fun z =>
      mul_nonneg (weight_pos _ _).le (sq_nonneg _))
  obtain ⟨H,_,_,_,⟨_,_,i,X,J,rfl,d⟩,he⟩ :=
    grid_fixed P F T hη (Advance W μ T n g) step half
  refine ⟨X,J,d.congr ?_,i⟩
  filter_upwards [he] with z hz
  have h := fb.lip H (cellField X) z
  rw [hz,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.solve_grid
#print axioms Unified.Theory12.DC30.solve_grid
