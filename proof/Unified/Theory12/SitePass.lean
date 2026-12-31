import Unified.Theory12.GivenLocal
import Unified.Theory12.LatticePass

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

theorem grid_family (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X J : Lattice Ω} (h : ∀ n, SiteEquation W μ T ξ γ (X n) (J n)) :
    ∃ M : Primitives Ω, (∀ n, CellLaw W μ T ξ γ (X n) (M n)) ∧
      ∀ᵐ ω ∂P, ∀ n s j, J n (min s T).toNNReal ω j = M n s ω j := by
  choose M hm he using fun n =>
    (given_reads (Nat.succ_pos (n+1)) hT hξ hg hg' (h n)).2.2
  exact ⟨M,hm,ae_all_iff.mpr he⟩

theorem site_equation_field (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X J : Lattice Ω} (h : ∀ n, SiteEquation W μ T ξ γ (X n) (J n))
    (hN : WhiteEquation W (shifted Set.univ ξ γ) μ N v) :
    MemLp (frame T (realField v)) 2 (planeNoise P) ∧
    (∀ n, MemLp (frame T (cellField (X n))) 2 (planeNoise P)) ∧
    Tendsto (fun n => ∫ z, (frame T (cellField (X n)) z -
      frame T (realField v) z)^2 ∂planeNoise P) atTop (𝓝 0) := by
    obtain ⟨_,hm,_⟩ := grid_family hT.le hξ hg hg' h
    exact weak_equation_field hT hξ hg hg' hm hN

theorem site_equation_pair (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X J : Lattice Ω} (h : ∀ n, SiteEquation W μ T ξ γ (X n) (J n))
    (hp : ∀ n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X n T.toNNReal ω j)
    (hN : WhiteEquation W (shifted Set.univ ξ γ) μ N v) (g : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun n ω => observe g
      (cellMeasure (Nat.succ_pos (n+1)) (X n T.toNNReal ω)))
      atTop (fun ω => observe g (N T.toNNReal ω)) := by
    obtain ⟨_,hm,_⟩ := grid_family hT.le hξ hg hg' h
    exact weak_equation_pair hT hξ hg hg' hm hp hN g

variable {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ}
    {X J : ι → Lattice Ω} {v₀ : ι → Paths.Field Ω}
    {N₀ : ι → Paths.Process Ω}

/-- One white noise for every mesh and start. For each subsequence there is
a single further subsequence with almost sure joint weak convergence. -/
theorem site_pass_subseq (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (X i n) (J i n))
    (hp : ∀ i n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X i n T.toNNReal ω j)
    (hN : ∀ i, WhiteEquation W (shifted Set.univ ξ γ) (μ₀ i) (N₀ i) (v₀ i))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n i => cellMeasure (Nat.succ_pos (s (r n)+1))
        (X i (s (r n)) T.toNNReal ω)) atTop (𝓝 (fun i => N₀ i T.toNNReal ω)) :=
  joint_weak_subseq (M := fun n ω i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω))
    (N := fun ω i => N₀ i T.toNNReal ω)
    (fun i j => site_equation_pair hT hξ hg hg' (h i) (hp i) (hN i) (probe j)) s hs

/-- Joint convergence in probability through all continuous observations
of the weak measure topology. No terminal test equation is an input. -/
theorem site_pass_gaussian (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ i n, SiteEquation W (μ₀ i) T ξ γ (X i n) (J i n))
    (hp : ∀ i n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X i n T.toNNReal ω j)
    (hN : ∀ i, WhiteEquation W (shifted Set.univ ξ γ) (μ₀ i) (N₀ i) (v₀ i))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    TendstoInMeasure P
      (fun n ω => ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω)))
      atTop (fun ω => ψ (fun i => N₀ i T.toNNReal ω)) := by
    choose M hm _ using fun i => grid_family hT.le hξ hg hg' (h i)
    exact lattice_pass_gaussian hT hξ hg hg' hm hp hN hc

end Unified.Theory12
