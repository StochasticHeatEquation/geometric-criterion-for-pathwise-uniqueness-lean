import ScalarComplete
import Unified.Theory12.SiteOrder

/-! Additive site response with arbitrary predictable input on each tile.
The spatial factor need not be constant within the tile. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B : ℝ × Ω × ℝ → ℝ}

def tileIn (j : sites n) (B : ℝ × Ω × ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  (tile n j.val).indicator (fun _ => B z / (1/(n:ℝ))) z.2.2

def emitted (X : ℝ≥0 → Ω → sites n → ℝ) := frame 1 (cellField X)

structure Driven (W : WhiteNoise P F) (μ : Measure ℝ) (B : ℝ × Ω × ℝ → ℝ)
    (X J : ℝ≥0 → Ω → sites n → ℝ) : Prop where
  ad : ∀ i, Adapted F (fun t ω => X t ω i)
  cont : ∀ ω i, Continuous (fun t => X t ω i)
  cad : ∀ i, Adapted F (fun t ω => J t ω i)
  cc : ∀ ω i, Continuous (fun t => J t ω i)
  zero : ∀ ω i, J 0 ω i = 0
  eqn : ∀ᵐ ω ∂P, HeatPath (1/n) 1 (seed n μ) (fun s => X s ω) (fun s => J s ω) 0
  noise : ∀ (j : sites n) (s : ℝ), Reads W (fun ω => J s.toNNReal ω j)
    (fun z => before s z.1 (tileIn j B z))

omit [IsProbabilityMeasure P] in
theorem tile_mem (i : sites n) (h : MemLp B 2 (planeNoise P)) :
    MemLp (tileIn i B) 2 (planeNoise P) := by
  have hm : MeasurableSet {z : ℝ × Ω × ℝ | z.2.2 ∈ tile n i.val} :=
    measurable_snd.snd (show MeasurableSet (tile n i.val) from measurableSet_Ico)
  refine ((h.mul_const (1/(n:ℝ))⁻¹).indicator hm.nullMeasurableSet).ae_eq
    (ae_of_all _ fun z => ?_)
  simp only [tileIn,div_eq_mul_inv,Set.indicator,mem_ofPred_eq]

theorem Driven.predict (d : Driven W μ B X J) (hn : 0 < n) :
    PredictableField F (cellField X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField
  simp only [cellField, ← step_single hn]
  exact Finset.measurable_fun_sum _ fun j _ => by
    unfold Set.indicator
    exact Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from
      measurableSet_Ico)) ((continuous_pred (d.ad j) (fun w => d.cont w j)).comp measurable_fst)
      measurable_const

theorem Driven.response (d : Driven W μ B X J) (mb : Measurable B)
    {t : ℝ} (ht : t ∈ Icc 0 1) (i : sites n) :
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
  · filter_upwards [d.eqn] with ω hw
    intro r hr j
    have h : r.toNNReal ≤ 1 :=
      Real.toNNReal_le_iff_le_coe.mpr (by simpa using hr.2.trans ht.2)
    simpa only [driftPath,gen_test,heatDrift,Pi.zero_apply,add_zero,
      Real.coe_toNNReal _ hr.1] using hw r.toNNReal h j

theorem Driven.grid [IsFiniteMeasure μ] (d : Driven W μ B X J) (hn : 0 < n)
    (mb : Measurable B) (cb : confined 1 B) {p : ℝ × ℝ} (hp : p ∈ slab 1) :
    Reads W (fun ω => row (emitted X) p ω - startValue n μ p.1 p.2)
      (fun z => gridImpulse n 1 z.1 z.2.2 p * B z) := by
  have hrow (ω) : row (emitted X) p ω = stair (X p.1.toNNReal ω) p.2 := by
    simp only [row,emitted,frame_value,ite_eq_left hp.1,cellField]
  rw [show startValue n μ p.1 p.2 = stair (semigroup n p.1 *ᵥ seed n μ) p.2
    from (seed_integral hn μ _ _).symm]
  by_cases hx : cell n p.2 ∈ sites n
  · let i : sites n := ⟨cell n p.2,hx⟩
    have hi : cell n p.2 = i.val := rfl
    refine reads_congr (d.response mb ⟨hp.1.1.le,hp.1.2.le⟩ i)
      (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
    · simp only [hrow,stair_inside hi]
    · by_cases hz : z.1 ∈ Ioo (0:ℝ) 1
      · by_cases ht : z.1 < p.1
        · have hh : p + (-z.1,(0:ℝ)) ∈ slab 1 := ⟨⟨by change 0 < p.1 + -z.1; linarith,
            by change p.1 + -z.1 < 1; linarith [hp.1.2,hz.1]⟩,mem_univ _⟩
          have ht' : z.1 ∈ Ico 0 p.1 := ⟨hz.1.le,ht⟩
          simp only [gridImpulse,indicator_of_mem hh,Prod.fst_add,Prod.snd_add,add_zero,
            before,ite_eq_left ht',tileIn,← sub_eq_add_neg]
          exact (step_row hn i hi (p.1-z.1) z.2.2 0 (fun _ => B z)).symm
        · have hh : p + (-z.1,(0:ℝ)) ∉ slab 1 :=
            fun h => ht (by have h' : 0 < p.1 + -z.1 := h.1.1; linarith)
          simp [gridImpulse,hh,before,ht]
      · simp [cb z hz,tileIn,before,Set.indicator,ite_self]
  · refine reads_congr (reads_zero W) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
    · simp [hrow,stair_outside hx]
    · simp [gridImpulse,Set.indicator,kernel_out _ (.inr hx),ite_self]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.Driven.grid
#print axioms Unified.Theory12.DC30.Driven.grid
