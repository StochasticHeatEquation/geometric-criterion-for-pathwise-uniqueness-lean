import L44.Entry
import L44.Terminal

/-! Deterministic obligations on the finite raw bands. This module
assembles the unbounded, common-driver density comparison, including
its localization and cap removal, with no assertion about insertion lists. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

structure StepFacts (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u v : ℝ≥0 → Ω → ℝ → ℝ) (ξ ν : Law Ω) (q r : Emission Ω) : Prop where
  mem : ∀ᵐ ω ∂P, Integrable (vecTest v ω) (box T univ)
  prior : HistoryComparison D T U δ M c u v
  killed : DampedRead D ((openInterval I).test Wiener) T U δ M L c u ξ q
  free : DampedRead D heatTest T U δ M L c v ν r

def LocalFacts (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (L : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (ξ ν : Law Ω) (q r : Emission Ω), PairData F P I T ξ ν q r →
    ∀ k : ℕ, Limited P T k ξ q → Limited P T k ν r →
    ∀ M δ : ℝ, 0 < δ → δ < M → ∀ u v,
    Band D (stableHeat (some I)) T U δ M c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) →
    Band D freeHeat T U δ M c v (startFlow ν + sourceFlow r) →
    StepFacts D I T U δ M L c u v ξ ν q r

include hu hb hc in
theorem bounded_from_facts (hn : ∀ t ω x, 0 ≤ c t ω x) (h : LocalFacts D I T U L c) :
    BoundedOrder D I T U c := by
  intro ξ ν q r data k hx hy M δ hd hM u v x y
  obtain ⟨hi,hh,hl,hr⟩ := h ξ ν q r data k hx hy M δ hd hM u v x y
  exact terminal_order D hu hb hc hd hn data x.1 y.1 y.2.1 hi hh hl hr

theorem zero_from_bounded (h : BoundedOrder D I T U c) : ZeroOrder D I T U c :=
  fun ξ ν data => h ξ ν 0 0 data

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem finite_from_facts (hn : ∀ t ω x, 0 ≤ c t ω x) (h : LocalFacts D I T U L c)
    (data : PairData F P I T ξ ν q r) : FiniteOrder D I T U c ξ ν q r :=
  finite_order_of_layers D hu hb hc data (bands D hu hb hc (bounded_from_facts D hu hb hc hn h))

include hu hb in
theorem density_from_facts (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (small : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      LocalFacts D I T U L d) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν :=
  original_stable_density D hu hb data pc hL hbound fun ht d hm hn =>
    bounded_from_facts D hu hb hm hn (small ht d hm hn)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.bounded_from_facts
#print axioms Unified.DotTakeover.L44.zero_from_bounded
#print axioms Unified.DotTakeover.L44.finite_from_facts
#print axioms Unified.DotTakeover.L44.density_from_facts
