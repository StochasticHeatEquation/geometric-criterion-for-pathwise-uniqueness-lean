import Unified.Theory12.OrderedPass

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P] {J Y K : ℝ≥0 → Ω → sites n → ℝ}
    {ν : Measure ℝ}

omit m in
theorem cell_variance (hn : 0 < n) (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ)
    (s : ℝ≥0) (ω : Ω) (j : sites n) :
    (∫ y, siteSource ξ γ X j s ω y ^ 2) =
      (2 / (1/(n:ℝ))) * sigma0 ξ γ (X s ω j) ^ 2 := by
  simpa only [siteSource,signal,one_mul] using
    signal_variance (b := sigma0 ξ γ) (e := 1) (A := tile n j.val)
      measurableSet_Ico (by positivity) (tile_length hn j.val) (fun t w => X t w j) s ω

/-- Pathwise uniqueness for two already given solutions driven by the same W. -/
theorem site_pathwise_unique (hn : 0 < n) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : SiteEquation W μ T ξ γ X J)
    (hv : SiteEquation W μ T ξ γ Y K) :
    ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, X t ω = Y t ω := by
  filter_upwards [site_order hn hT hξ hg hg' hu hv (fun _ => le_rfl),
    site_order hn hT hξ hg hg' hv hu (fun _ => le_rfl)] with ω ha hb
  intro t ht
  exact funext fun j => le_antisymm (ha t ht j) (hb t ht j)

/-- Every ordered pair of starts is compared on the same event as all
nonnegativity assertions. Ordering here is only required for the actual
cell seeds at the specific mesh. -/
theorem ordered_family (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ} {U V : ι → Lattice Ω}
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (U i n) (V i n)) :
    ∀ᵐ ω ∂P, ∀ n, ∀ t ≤ T.toNNReal, ∀ i,
      (∀ j, 0 ≤ U i n t ω j) ∧ ∀ i', (∀ j, seed (n+2) (μ₀ i) j ≤ seed (n+2) (μ₀ i') j) →
        ∀ j, U i n t ω j ≤ U i' n t ω j := by
  refine ae_all_iff.mpr fun n => ?_
  have hp := ae_all_iff.mpr (fun i => site_nonneg (Nat.succ_pos (n+1)) hT hξ hg hg' (h i n))
  have he (i i' : ι) : ∀ᵐ ω ∂P,
      (∀ j, seed (n+2) (μ₀ i) j ≤ seed (n+2) (μ₀ i') j) →
        ∀ t ≤ T.toNNReal, ∀ j, U i n t ω j ≤ U i' n t ω j := by
    by_cases hs : ∀ j, seed (n+2) (μ₀ i) j ≤ seed (n+2) (μ₀ i') j
    · exact (site_order (Nat.succ_pos (n+1)) hT hξ hg hg' (h i n) (h i' n) hs).mono
        fun _ hw _ => hw
    exact ae_of_all _ fun _ hseed => False.elim (hs hseed)
  filter_upwards [hp,ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with ω ha hb
  exact fun t ht i => ⟨ha i t ht,fun i' hs => hb i i' hs t ht⟩

end Unified.Theory12
