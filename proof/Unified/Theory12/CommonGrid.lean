import Unified.Theory12.SitePass

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P] [IsFiniteMeasure μ]
    {J : ℝ≥0 → Ω → sites n → ℝ}

omit [IsFiniteMeasure μ] in
theorem site_initial (hT : 0 ≤ T) (hg : 0 ≤ γ) (h : SiteEquation W μ T ξ γ X J) :
    ∀ᵐ ω ∂P, ∀ j, J 0 ω j = 0 ∧ X 0 ω j = seed n μ j := by
  obtain ⟨hl,he⟩ := given_local hg h
  filter_upwards [he,h.equation] with ω hw ha
  intro j
  have hz := (hw 0 j).trans (nativeGrid_zero hl 0 le_rfl ω j)
  simp only [min_eq_left hT,Real.toNNReal_zero] at hz
  exact ⟨hz,by simpa [hz] using ha 0 ⟨le_rfl,hT⟩ j⟩

theorem site_isometry (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : SiteEquation W μ T ξ γ X J)
    (j : sites n) :
    MemLp (blockNoise T ξ γ X j) 2 (planeNoise P) ∧
    MemLp (fun ω => J T.toNNReal ω j) 2 P ∧
    (∫ ω, J T.toNNReal ω j ^ 2 ∂P) = ∫ z, blockNoise T ξ γ X j z ^ 2 ∂planeNoise P := by
  have hr := (given_reads hn hT hξ hg hg' h).2.1 j T
  have he : (fun z => before T z.1 (blockNoise T ξ γ X j z)) = blockNoise T ξ γ X j := by
    ext z
    simp only [blockNoise,before]
    split <;> rfl
  rw [he,min_self] at hr
  exact ⟨reads_L2 hr,reads_second hr⟩

/-- Simultaneous identification over every start, mesh, real time and site.
In particular all primitives start at zero and stay constant after T. -/
theorem common_grid_versions (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ} {U V : ι → Lattice Ω}
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (U i n) (V i n)) :
    ∃ M : ι → Primitives Ω, (∀ i n, CellLaw W (μ₀ i) T ξ γ (U i n) (M i n)) ∧
      ∀ᵐ ω ∂P, ∀ i n, ∀ j, (V i n 0 ω j = 0 ∧ U i n 0 ω j = seed (n+2) (μ₀ i) j) ∧
        ∀ s : ℝ, V i n (min s T).toNNReal ω j = M i n s ω j := by
  choose M hm he using fun i => grid_family hT hξ hg hg' (h i)
  refine ⟨M,hm,ae_all_iff.mpr fun i => ?_⟩
  filter_upwards [he i,ae_all_iff.mpr fun n => site_initial hT hg (h i n)] with ω ha hb
  exact fun n j => ⟨hb n j,fun s => ha n s j⟩

end Unified.Theory12
