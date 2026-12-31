import ReadPath
import BandLimit

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {T : ℝ} {t : ℝ≥0} {μ : Measure ℝ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {M : ℝ → Ω → sites n → ℝ}

theorem before_cont {s : ℝ≥0} {x y : ℝ} (h : x ≠ (s:ℝ)) :
    ContinuousAt (fun r : ℝ≥0 => before r x y) s := by
  by_cases hp : 0 ≤ x
  · rcases lt_or_gt_of_ne h with h'|h'
    · apply (continuousAt_const (y := y)).congr
      filter_upwards [(NNReal.continuous_coe.tendsto s).eventually (lt_mem_nhds h')] with r hr
      simp [before, show x ∈ Ico (0:ℝ) r from ⟨hp,hr⟩]
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [(NNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds h')] with r hr
      have hn : x ∉ Ico (0:ℝ) r := fun hx => hx.2.not_ge (le_of_lt hr)
      simp [before,hn]
  · simp [before,hp,continuousAt_const]

theorem variation_moment {B : sites n → ℝ × Ω × ℝ → ℝ}
    (i : sites n) (hB : ∀ j, MemLp (fun z => before t z.1 (B j z)) 2 (planeNoise P))
    (hr : ∀ s ≤ t, Reads W (fun ω => X s ω i - (semigroup n s *ᵥ seed n μ) i)
      (fun z => ∑ j, semigroup n (s-z.1) i j * before s z.1 (B j z))) :
    MomentPath P t (fun s ω => X s ω i) := by
  choose C hC using fun j => (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    (entry_cont i j).continuousOn
  let L (z : ℝ × Ω × ℝ) := ∑ j, C j * ‖before t z.1 (B j z)‖
  have hi : MemLp L 2 (planeNoise P) :=
    memLp_finsetSum Finset.univ fun j _ => (hB j).norm.const_mul (C j)
  refine moment_of_reads hr ?_ hi ?_ ?_
  · simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ => ((entry_cont i j).comp NNReal.continuous_coe).mul
      continuous_const
  · intro s hs z
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hz : z.1 ∈ Ico (0:ℝ) s
    · have hz' : z.1 ∈ Ico (0:ℝ) t := ⟨hz.1,hz.2.trans_le (NNReal.coe_le_coe.mpr hs)⟩
      simp only [before,ite_eq_left hz,ite_eq_left hz',norm_mul]
      exact mul_le_mul_of_nonneg_right (hC j _ ⟨sub_nonneg.mpr hz.2.le,
        (sub_le_self _ hz.1).trans (NNReal.coe_le_coe.mpr hs)⟩) (norm_nonneg _)
    · have hc := (norm_nonneg _).trans (hC j 0 ⟨le_rfl,t.coe_nonneg⟩)
      simp only [before,ite_eq_right hz,mul_zero,norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
  · intro s _
    filter_upwards [noise_ne P s] with z hz
    apply tendsto_finsetSum
    intro j _
    exact
      ((entry_cont i j).continuousAt.comp (NNReal.continuous_coe.continuousAt.sub
        continuousAt_const)).mul (before_cont hz)

theorem site_moment (h : CellLaw W μ T ξ γ X M) (ht : (t:ℝ) ≤ T) (i : sites n) :
    MomentPath P t (fun s ω => X s ω i) := by
  apply variation_moment (W := W) (μ := μ) (B := blockNoise T ξ γ X) i
    (fun j => reads_L2 (h.noise j t))
  intro s hs
  simpa only [Real.toNNReal_coe] using cell_variation h
    (t := (s:ℝ)) ⟨s.coe_nonneg,(NNReal.coe_le_coe.mpr hs).trans ht⟩ i

theorem driven_moment {B : ℝ × Ω × ℝ → ℝ} (h : AllDriven W μ B X J)
    (mb : Measurable B) (t : ℝ≥0) (i : sites n) :
    MomentPath P t (fun s ω => X s ω i) := by
  apply variation_moment (W := W) (μ := μ) (B := fun j => tileIn j B) i
    (fun j => reads_L2 (h.noise j t))
  intro s hs
  simpa only [Real.toNNReal_coe] using h.response (T := t) mb
    (t := (s:ℝ)) ⟨s.coe_nonneg,NNReal.coe_le_coe.mpr hs⟩ i

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.site_moment
#print axioms Unified.Theory12.DC30.site_moment
#check Unified.Theory12.DC30.driven_moment
#print axioms Unified.Theory12.DC30.driven_moment
