import L44.FieldCompare

/-! The two independent, single-solution deterministic targets.
Neither mentions the other solution. Only the budgets introduced
inside the already checked localization are used. -/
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

open Unified.Theory11.BandClosure (freeK)

def SingleLaw (A : Heat) (K : RowK) (B : TestFamily)
    (G : Law Ω → Emission Ω → Ω → ℝ × ℝ → ℝ) (T : ℝ≥0) (U : Set ℝ) (L : ℝ)
    (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (ξ : Law Ω) (q : Emission Ω), Measurable[F 0] ξ → Density F P T q →
    (∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)) →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ q (ω,p)) →
    ∀ k : ℕ, Limited P T k ξ q → ∀ M δ : ℝ, 0 < δ → δ < M →
    ∀ u, Band D A T U δ M c u (G ξ q) →
    DampedField D K T U δ M L c u ξ q ∧ DampedRead D B T U δ M L c u ξ q

def SingleKilled (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (L : ℝ)
    (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  SingleLaw D (stableHeat (some I)) ((openInterval I).density Wiener)
    ((openInterval I).test Wiener)
    (fun ξ q => (openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) T U L c

def SingleFree (T : ℝ≥0) (U : Set ℝ) (L : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  SingleLaw D freeHeat freeK heatTest (fun ξ q => startFlow ξ + sourceFlow q) T U L c

include hu hb hc in
theorem local_of_single (hn : ∀ t ω x, 0 ≤ c t ω x)
    (left : SingleKilled D I T U L c) (right : SingleFree D T U L c) :
    LocalFacts D I T U L c := by
  intro ξ ν q r data k hx hy M δ hd hm u v x y
  obtain ⟨hl,hl'⟩ := left ξ q data.x data.left data.sqLeft
    (data.source.mono fun _ h => h.mono fun _ e => e.1) k hx M δ hd hm u x
  obtain ⟨hr,hr'⟩ := right ν r data.y data.right data.sqRight
    (data.source.mono fun _ h => h.mono fun _ e => e.1.trans e.2.1) k hy M δ hd hm v y
  exact pair_from_fields D hu hb hc hd hn data y.1 y.2.1 hl hr hl' hr'

include hu hb hc in
theorem bounded_of_single (hn : ∀ t ω x, 0 ≤ c t ω x)
    (left : SingleKilled D I T U L c) (right : SingleFree D T U L c) :
    BoundedOrder D I T U c :=
  bounded_from_facts D hu hb hc hn (local_of_single D hu hb hc hn left right)

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem finite_of_single (hn : ∀ t ω x, 0 ≤ c t ω x)
    (left : SingleKilled D I T U L c) (right : SingleFree D T U L c)
    (data : PairData F P I T ξ ν q r) : FiniteOrder D I T U c ξ ν q r :=
  finite_from_facts D hu hb hc hn (local_of_single D hu hb hc hn left right) data

include hu hb in
theorem density_of_single (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (left : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      SingleKilled D I T U L d)
    (right : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      SingleFree D T U L d) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν :=
  density_from_facts D hu hb data pc hL hbound fun ht d hm hn =>
    local_of_single D hu hb hm hn (left ht d hm hn) (right ht d hm hn)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.local_of_single
#print axioms Unified.DotTakeover.L44.bounded_of_single
#print axioms Unified.DotTakeover.L44.finite_of_single
#print axioms Unified.DotTakeover.L44.density_of_single
