import Unified.Theory12.SquareRule
import Unified.Theory12.BandDiff

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def sample (T : ℝ≥0) (i : ℕ) := min (denseSeq ℝ≥0 i) T

def large (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∃ j, 1/64 ≤ X (sample T j) ω ^ 2}

theorem band_doob (rule : SquareRule P F) {X : ℝ≥0 → Ω → ℝ}
    (hm : Martingale X F P) (hx : ∀ t, MemLp (X t) 2 P) (T : ℝ≥0) :
    (1/64 : ℝ≥0∞) * P (large T X) ≤ ENNReal.ofReal (∫ ω, X T ω ^ 2 ∂P) := by
  have hd := doob_countableGrid (rule hm hx) (fun _ _ => sq_nonneg _)
    (sample T) T (fun _ => min_le_right ..) (1/64)
  norm_num [large] at hd ⊢
  exact hd

theorem small_samples {ι : Type*} [Fintype ι] (rule : SquareRule P F)
    {X : ℕ → ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hm : ∀ n i, Martingale (X n i) F P)
    (hx : ∀ n i t, MemLp (X n i t) 2 P)
    (hl : ∀ i, Tendsto (fun n => ∫ ω, X n i T ω ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ∀ i j, |X n i (sample T j) ω| < 1/8 := by
  let E (n : ℕ) := ⋃ i, large T (X n i)
  have hzero (k : ℕ) : P (⋂ n ≥ k, E n) = 0 := by
    have lim : Tendsto (fun n => ∑ i, ENNReal.ofReal (∫ ω, X n i T ω ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ =>
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl i))
    have he : (1/64 : ℝ≥0∞) * P (⋂ n ≥ k, E n) ≤ 0 := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop k] with n hn
      have hE : P (⋂ m ≥ k, E m) ≤ P (E n) := measure_mono fun _ hw =>
        mem_iInter.mp (mem_iInter.mp hw n) hn
      refine (mul_le_mul_of_nonneg_left (hE.trans (measure_iUnion_fintype_le P
        (fun i => large T (X n i)))) bot_le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => band_doob rule (hm n i) (hx n i) T
    exact (mul_eq_zero.mp (bot_unique he)).resolve_left (by norm_num)
  filter_upwards [ae_all_iff.mpr (fun k => show ∀ᵐ ω ∂P, ω ∉ ⋂ n ≥ k, E n by
    simp only [ae_iff,not_not]; exact hzero k)] with ω hw
  apply frequently_atTop.mpr
  intro k
  have hh := hw k
  simp only [mem_iInter] at hh
  push Not at hh
  obtain ⟨n,hn,he⟩ := hh
  refine ⟨n,hn,fun i j => ?_⟩
  have hb : X n i (sample T j) ω ^ 2 < 1/64 :=
    lt_of_not_ge fun h => he (mem_iUnion.mpr ⟨i,j,h⟩)
  rw [abs_lt]
  constructor <;> nlinarith

end Unified.Theory12
