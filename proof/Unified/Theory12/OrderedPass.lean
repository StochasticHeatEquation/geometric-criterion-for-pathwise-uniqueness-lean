import Unified.Theory12.SiteOrder

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

variable [F.IsRightContinuous] [F.IsComplete P]

open Couple

theorem terminal_site_nonneg (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X J : Lattice Ω} (h : ∀ n, SiteEquation W μ T ξ γ (X n) (J n)) :
    ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ X n T.toNNReal ω i :=
  fun n => (site_nonneg (Nat.succ_pos (n+1)) hT hξ hg hg' (h n)).mono
    fun _ hw => hw _ le_rfl

theorem site_pair_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X J : Lattice Ω} (h : ∀ n, SiteEquation W μ T ξ γ (X n) (J n))
    (hN : WhiteEquation W (shifted Set.univ ξ γ) μ N v) (g : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun n ω => observe g
      (cellMeasure (Nat.succ_pos (n+1)) (X n T.toNNReal ω)))
      atTop (fun ω => observe g (N T.toNNReal ω)) :=
  site_equation_pair hT hξ hg hg' h (terminal_site_nonneg hT.le hξ hg hg' h) hN g

variable {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ}
    {X J : ι → Lattice Ω} {v₀ : ι → Paths.Field Ω}
    {N₀ : ι → Paths.Process Ω}

/-- One white noise for every mesh and start. For each subsequence there is
a single further subsequence with almost sure joint weak convergence. -/
theorem ordered_site_subseq (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (X i n) (J i n))
    (hN : ∀ i, WhiteEquation W (shifted Set.univ ξ γ) (μ₀ i) (N₀ i) (v₀ i))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n i => cellMeasure (Nat.succ_pos (s (r n)+1))
        (X i (s (r n)) T.toNNReal ω)) atTop (𝓝 (fun i => N₀ i T.toNNReal ω)) :=
  site_pass_subseq hT hξ hg hg' h
    (fun i => terminal_site_nonneg hT.le hξ hg hg' (h i)) hN s hs

/-- Joint convergence in probability through all continuous observations
of the weak measure topology. No terminal test equation is an input. -/
theorem site_pass_without_hp (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (X i n) (J i n))
    (hN : ∀ i, WhiteEquation W (shifted Set.univ ξ γ) (μ₀ i) (N₀ i) (v₀ i))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    TendstoInMeasure P
      (fun n ω => ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω)))
      atTop (fun ω => ψ (fun i => N₀ i T.toNNReal ω)) :=
  site_pass_gaussian hT hξ hg hg' h
    (fun i => terminal_site_nonneg hT.le hξ hg hg' (h i)) hN hc

end Unified.Theory12
