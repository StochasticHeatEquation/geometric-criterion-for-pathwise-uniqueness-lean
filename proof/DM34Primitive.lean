import DM34Integrate
import DM34Path

/-! Stochastic variation of constants under the original marked PRM.
Both components of the read are multiplied by the same backward heat row. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}

variable {b : ℝ}
def gateAt (b : ℝ) (B : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  before b s (B s ω y)

theorem backward (i j : sites n) (hb : 0 ≤ b)
    {M : ℝ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry M))
    (hB : Measurable (unmarked B))
    (h : ∀ t ∈ Icc 0 b, Mixed N S K (M t) (gateAt t B)) :
    Mixed N S K (fun ω => (1 : Matrix (sites n) (sites n) ℝ) i j * M b ω +
      ∫ s in (0:ℝ)..b, flux n (b-s) i j * M s ω)
      (fun t ω y => semigroup n (b-t) i j * gateAt b B t ω y) := by
  let r := fun s : ℝ => min b (max 0 s)
  have hr (s) : r s ∈ Icc 0 b :=
    ⟨le_min hb (le_max_left _ _), min_le_left _ _⟩
  have er (s) (hs : s ∈ Ioc 0 b) : r s = s :=
    by simp only [r,max_eq_right hs.1.le,min_eq_right hs.2]
  have mr : Measurable r := by unfold r; fun_prop
  have hc : Continuous (fun s => flux n (b-s) i j) :=
    (flux_cont i j).comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  have hu := h b ⟨hb,le_rfl⟩
  have e := mixed_integral (ν := volume.restrict (Ioc 0 b))
    (fun s => (h _ (hr s)).scale (flux n (b-s) i j))
    ((hc.measurable.comp measurable_fst).mul
      (hm.comp ((mr.comp measurable_fst).prodMk measurable_snd))) (by
      apply (hc.measurable.comp measurable_fst).mul
      unfold gateAt before
      apply Measurable.ite _ (hB.comp measurable_snd) measurable_const
      have mt : Measurable (fun z : ℝ × Ω × ℝ≥0 × ℝ => (z.2.2.1 : ℝ)) := by fun_prop
      exact (measurableSet_le measurable_const mt).inter
        (measurableSet_lt mt (mr.comp measurable_fst)))
    (hu.scale C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t ω y
      rw [er s hs]
      by_cases ht : (t : ℝ) ∈ Ico 0 s
      · have ht' : (t : ℝ) ∈ Ico 0 b := ⟨ht.1,ht.2.trans_le hs.2⟩
        simp only [gateAt,before,ite_eq_left ht,ite_eq_left ht',norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC s ⟨hs.1.le,hs.2⟩).trans (le_abs_self _))
          (norm_nonneg _)
      · simp [gateAt,before,ht])
  refine ((hu.scale ((1 : Matrix (sites n) (sites n) ℝ) i j)).add e).congr
    (ae_of_all _ fun ω => ?_) ?_
  · simp only [intervalIntegral.integral_of_le hb]
    exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [er s hs])
  · funext t ω y
    unfold gateAt
    rw [← flux_gate i j hb]
    exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [er s hs])

variable {v : Theory11.State (sites n)} {W : Ω → Theory11.Path (sites n)}
theorem jump_mild (v : Theory11.State (sites n)) (hb : 0 ≤ b)
    {B : sites n → ℝ≥0 → Ω → ℝ → ℝ}
    (hw : ∀ ω, IsCadlag (W ω))
    (hm : ∀ i, Measurable (fun z : ℝ × Ω => residualAt v (W z.2) z.1 i))
    (hB : ∀ i, Measurable (unmarked (B i)))
    (h : ∀ i t, t ∈ Icc 0 b → Mixed N S K (fun ω => residualAt v (W ω) t i) (gateAt t (B i)))
    (i : sites n) :
    Mixed N S K (fun ω => traj (W ω) b i - (semigroup n b *ᵥ v) i)
      (fun t ω y => ∑ j, semigroup n (b-t) i j * gateAt b (B j) t ω y) := by
  refine (mixed_sum N S K Finset.univ _ _ fun j => backward i j hb
    (M := fun t ω => residualAt v (W ω) t j) (hm j) (hB j) (h j)).congr ?_ rfl
  exact ae_of_all _ fun ω => jump_variation (hw ω) v hb i

end Unified.Laplace30.DualOrder.Mesh
