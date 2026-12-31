import GridDrive

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B : ℝ × Ω × ℝ → ℝ}

variable {T : ℝ}

theorem AllDriven.response (d : AllDriven W μ B X J) (mb : Measurable B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : sites n) :
    Reads W (fun ω => X t.toNNReal ω i - (semigroup n t *ᵥ seed n μ) i)
      (fun z => ∑ j, semigroup n (t-z.1) i j * before t z.1 (tileIn j B z)) := by
  have hj (j) : Measurable (fun p : ℝ × Ω => J p.1.toNNReal p.2 j) :=
    ((continuous_pred (d.cad j) (fun w => d.cc w j)).mono (predictable_le_ambient F) le_rfl).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hB (j : sites n) : Measurable (tileIn j B) := by
    unfold tileIn Set.indicator
    exact Measurable.ite (measurable_snd.snd (show MeasurableSet (tile n j.val)
      from measurableSet_Ico)) (mb.div_const _) measurable_const
  apply grid_variation (seed n μ) ht.1 (X := fun r => X r.toNNReal)
    (M := fun r => J r.toNNReal) _ _ hj hB d.noise i
  · exact ae_of_all _ fun ω j => (d.cont ω j).comp continuous_real_toNNReal
  · filter_upwards with ω
    have hw := d.full ω T.toNNReal
    intro r hr j
    have h : r.toNNReal ≤ T.toNNReal := Real.toNNReal_mono (hr.2.trans ht.2)
    simpa only [driftPath,gen_test,heatDrift,Pi.zero_apply,add_zero,
      Real.coe_toNNReal _ hr.1] using hw r.toNNReal h j

theorem AllDriven.grid [IsFiniteMeasure μ] (d : AllDriven W μ B X J) (hn : 0 < n)
    (mb : Measurable B) (cb : confined T B) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    Reads W (fun ω => row (frame T (cellField X)) p ω - startValue n μ p.1 p.2)
      (fun z => gridImpulse n T z.1 z.2.2 p * B z) := by
  have hrow (ω) : row (frame T (cellField X)) p ω = stair (X p.1.toNNReal ω) p.2 := by
    simp only [row,frame_value,ite_eq_left hp.1,cellField]
  rw [show startValue n μ p.1 p.2 = stair (semigroup n p.1 *ᵥ seed n μ) p.2
    from (seed_integral hn μ _ _).symm]
  by_cases hx : cell n p.2 ∈ sites n
  · let i : sites n := ⟨cell n p.2,hx⟩
    have hi : cell n p.2 = i.val := rfl
    refine reads_congr (d.response (T := T) mb ⟨hp.1.1.le,hp.1.2.le⟩ i)
      (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
    · simp only [hrow,stair_inside hi]
    · by_cases hz : z.1 ∈ Ioo (0:ℝ) T
      · by_cases ht : z.1 < p.1
        · have hh : p + (-z.1,(0:ℝ)) ∈ slab T := ⟨⟨by change 0 < p.1 + -z.1; linarith,
            by change p.1 + -z.1 < T; linarith [hp.1.2,hz.1]⟩,mem_univ _⟩
          have ht' : z.1 ∈ Ico 0 p.1 := ⟨hz.1.le,ht⟩
          simp only [gridImpulse,indicator_of_mem hh,Prod.fst_add,Prod.snd_add,add_zero,
            before,ite_eq_left ht',tileIn,← sub_eq_add_neg]
          exact (step_row hn i hi (p.1-z.1) z.2.2 0 (fun _ => B z)).symm
        · have hh : p + (-z.1,(0:ℝ)) ∉ slab T :=
            fun h => ht (by have h' : 0 < p.1 + -z.1 := h.1.1; linarith)
          simp [gridImpulse,hh,before,ht]
      · simp [cb z hz,tileIn,before,Set.indicator,ite_self]
  · refine reads_congr (reads_zero W) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
    · simp [hrow,stair_outside hx]
    · simp [gridImpulse,Set.indicator,kernel_out _ (.inr hx),ite_self]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.AllDriven.grid
#print axioms Unified.Theory12.DC30.AllDriven.grid
