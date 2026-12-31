import Unified.Theory12.GridPrimitive
import Unified.Theory12.Unstop

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

open scoped Matrix

omit m in
theorem gate_sum (hn : 0 < n) {p : ℝ × ℝ} (hp : p ∈ slab T)
    (i : sites n) (hi : cell n p.2 = i.val)
    (v : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :
    gridImpulse n T z.1 z.2.2 p * burn T ξ γ v z =
      ∑ j, semigroup n (p.1-z.1) i j * before p.1 z.1 (gate T ξ γ v j z) := by
  by_cases h : z.1 ∈ Ioo 0 T
  · by_cases ht : z.1 < p.1
    · have he : p + (-z.1,(0:ℝ)) ∈ slab T := ⟨⟨by change 0 < p.1 + -z.1; linarith,
        by change p.1 + -z.1 < T; linarith [hp.1.2,h.1]⟩,Set.mem_univ _⟩
      have hh : z.1 ∈ Ico 0 p.1 := ⟨h.1.le,ht⟩
      simp only [gridImpulse,Set.indicator_of_mem he,Prod.fst_add,Prod.snd_add,add_zero,
        before,ite_eq_left hh,← sub_eq_add_neg]
      exact (step_row hn i hi (p.1-z.1) z.2.2 0 (fun _ => burn T ξ γ v z)).symm
    · have he : p + (-z.1,(0:ℝ)) ∉ slab T := fun hh =>
        ht (by have ha : 0 < p.1 + -z.1 := hh.1.1; linarith)
      simp [gridImpulse,he,before,ht]
  · simp [gate,burn_confined T ξ γ _ z h,before]

variable [F.IsRightContinuous] [F.IsComplete P] [IsFiniteMeasure μ]

theorem stopped_variation (rule : GridStopRule W) (hn : 0 < n)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : LocalCell W μ T ξ γ X) (ht : IsStoppingTime F τ)
    (hi : MemLp (frame T (stopField τ (cellField X))) 2 (planeNoise P))
    {p : ℝ × ℝ} (hp : p ∈ slab T) :
    ∃ Y, Reads W Y (fun z => gridImpulse n T z.1 z.2.2 p *
        burn T ξ γ (stopField τ (cellField X)) z) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
        row (frame T (cellField X)) p ω - startValue n μ p.1 p.2 = Y ω := by
  obtain ⟨M,hm,hr,ha⟩ := stopped_grid rule hn (hp.1.1.trans hp.1.2).le hξ hg hg' h ht hi
  have hv := (field_pred (local_pred h) hn).stopField ht
  unfold startValue
  rw [← seed_integral hn μ p.1 p.2]
  by_cases hx : cell n p.2 ∈ sites n
  · let i : sites n := ⟨cell n p.2,hx⟩
    have hi' : cell n p.2 = i.val := rfl
    have hy := reads_sum Finset.univ _ _ (fun j => primitive_read i j hp.1.1.le
      (M := fun s ω => M s ω j) (hm j) (gate_meas hv j) (hr j))
    refine ⟨_,reads_congr hy EventuallyEq.rfl
      (ae_of_all _ fun z => gate_sum hn hp i hi' _ z),?_⟩
    filter_upwards [ha] with ω hw
    intro hh
    simp only [row,frame_value,ite_eq_left hp.1,cellField,stair_inside hi']
    exact sub_eq_of_eq_add' (path_variation (seed n μ)
      (X := fun r => X r.toNNReal ω) (M := fun r => M r ω)
      (fun j => (h.cont ω j).comp continuous_real_toNNReal) hp.1.1.le
      (fun s hs => hw s ⟨hs.1,hs.2.trans hp.1.2.le⟩
        ((WithTop.coe_le_coe.mpr (Real.toNNReal_mono hs.2)).trans hh)) i)
  · refine ⟨_,reads_congr (reads_zero W) EventuallyEq.rfl
      (ae_of_all _ fun z => ?_),ae_of_all _ fun ω _ => ?_⟩
    · unfold gridImpulse Set.indicator
      dsimp only [Prod.fst_add,Prod.snd_add,add_zero]
      split <;> simp [kernel_out _ (.inr hx)]
    · simp [row,frame_value,hp.1,cellField,stair_outside hx]

end Unified.Theory12
