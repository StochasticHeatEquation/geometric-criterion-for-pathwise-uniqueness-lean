import Unified.Theory12.LocalReads

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem site_local (hg : 0 ≤ γ) (hp : ∀ i,
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.1 p.2 i))
    (hc : ∀ ω j, Continuous (fun t => X t ω j)) (j : sites n) :
    LocallySquareIntegrable P (siteSource ξ γ X j) := by
  intro s
  refine ae_of_all _ fun ω => ?_
  have hf : Continuous (fun r => Real.sqrt 2 * sigma0 ξ γ (X r ω j) / (1/(n:ℝ))) := by
    unfold sigma0
    exact (continuous_const.mul (((Real.continuous_rpow_const hg).comp
      ((continuous_const.max (hc ω j)).add continuous_const)).sub continuous_const)).div_const _
  have he : MemLp (Couple.Lip.slice (siteSource ξ γ X j) ω) 2 (Clock.spaceTime s) :=
    one_cell_L2 hf j s
  have hi := he.eLpNorm_lt_top
  rw [Couple.Lip.norm_energy (site_pred hp j)] at hi
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hi
  exact lt_irrefl _ hi

variable [F.IsRightContinuous] [F.IsComplete P] {J : ℝ≥0 → Ω → sites n → ℝ}

/-- Given solution with any versions of the primitive satisfying the defining
localized identities. The site noises share W. No moment assumption. -/
structure SiteEquation (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (X J : ℝ≥0 → Ω → sites n → ℝ) : Prop where
  adapted : ∀ j, Adapted F (fun t ω => X t ω j)
  cont : ∀ ω j, Continuous (fun t => X t ω j)
  integral : ∀ i, IsLocalIntegral W (H := siteSource ξ γ X i)
    (site_pred (fun j => continuous_pred (adapted j) (fun w => cont w j)) i)
    (fun t ω => J t ω i)
  equation : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) T, ∀ i,
    X t.toNNReal ω i = seed n μ i +
      (∫ s in (0:ℝ)..t,
        (zeroOutside (sites n) (X s.toNNReal ω) (i.val+1) +
         zeroOutside (sites n) (X s.toNNReal ω) (i.val-1) - 2 * X s.toNNReal ω i) /
          (2*(1/(n:ℝ))^2)) + J t.toNNReal ω i

theorem given_local (hg : 0 ≤ γ) (h : SiteEquation W μ T ξ γ X J) :
    ∃ hl : LocalCell W μ T ξ γ X, ∀ᵐ ω ∂P, ∀ s j,
      J (min s T).toNNReal ω j = nativeGrid hl s ω j := by
  have hp (i) := continuous_pred (h.adapted i) (fun w => h.cont w i)
  have hi (i) := site_local (P := P) (ξ := ξ) hg hp h.cont i
  have he := ae_all_iff.mpr (fun j => localIntegral_unique W _ (hi j) (h.integral j)
    (localIntegral_spec W _ (hi j)).1)
  refine ⟨⟨h.adapted,h.cont,hi,?_⟩,he.mono fun ω hw s j => hw j _⟩
  filter_upwards [h.equation,he] with ω ha hb
  intro t ht i
  simp only [driftPath,gen_test]
  exact (ha t ht i).trans (congrArg (_ + ·) (hb i _))

theorem given_reads_rule [IsFiniteMeasure μ] (rule : GridStopRule W) (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : SiteEquation W μ T ξ γ X J) :
    MemLp (frame T (cellField X)) 2 (planeNoise P) ∧
    (∀ j s, Reads W (fun ω => J (min s T).toNNReal ω j)
      (fun z => before s z.1 (blockNoise T ξ γ X j z))) ∧
    ∃ M, CellLaw W μ T ξ γ X M ∧
      ∀ᵐ ω ∂P, ∀ s j, J (min s T).toNNReal ω j = M s ω j := by
  obtain ⟨hl,he⟩ := given_local hg h
  have hc := nativeCellLaw_of_rule rule hn hT hξ hg hg' hl
  exact ⟨local_grid_L2 rule hn hT hξ hg hg' hl,
    fun j s => reads_congr (hc.noise j s) (he.mono fun _ hh => hh s j) EventuallyEq.rfl,
    _,hc,he⟩

theorem given_reads [IsFiniteMeasure μ] (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : SiteEquation W μ T ξ γ X J) :
    MemLp (frame T (cellField X)) 2 (planeNoise P) ∧
    (∀ j s, Reads W (fun ω => J (min s T).toNNReal ω j)
      (fun z => before s z.1 (blockNoise T ξ γ X j z))) ∧
    ∃ M, CellLaw W μ T ξ γ X M ∧
      ∀ᵐ ω ∂P, ∀ s j, J (min s T).toNNReal ω j = M s ω j :=
  given_reads_rule (base_rule W) hn hT hξ hg hg' h

end Unified.Theory12
