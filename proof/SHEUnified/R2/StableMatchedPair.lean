import SHEUnified.R2.StableVersionPair
import SHEUnified.R2.BandFieldOrder
import SHEUnified.R2.RecoveredCaps

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv

/-- Common impulse input. The comparison before the endpoint is needed
only on the countable ring. The terminal state itself includes all
impulses at the endpoint, even for a terminal time of zero. -/
theorem stable_pair_from_matched
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : ℝ × ℝ) {c d : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hd : Multiplier F U d L) (he : SameCoefficient P T U c U d)
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) {n : ℕ} {I : Inserts F n}
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval A).V)
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hk : ∀ i : ℕ, Capped D (stableHeat (some A)) T U (i+1 : ℝ) d (H i)
      (beforeInput I ((openInterval A).initial Wiener ξ) ((openInterval A).impulse Wiener)))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) d (K i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hband : ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ g j : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
      ∃ b e : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ,
      (∀ l, 0 < ε l) ∧ Tendsto ε atTop (𝓝 0) ∧ FieldLimit F P T g (H i) ∧
      FieldLimit F P T j (K i) ∧ (∀ s ≤ T, Matched P F s I g b ∧ Matched P F s I j e) ∧
      (∀ l k : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
        0 ≤ b l k p.1 ω p.2 ∧ b l k p.1 ω p.2 ≤ e l k p.1 ω p.2) ∧
      ∀ s ≤ T, ∀ l, (openInterval A).RawOrder D Wiener s U ε (i+1 : ℝ) d (b l) (e l)
        (priorStart s ((openInterval A).test Wiener s) ξ (I.limit l))
        (priorStart s (heatTest s) ξ (I.limit l))) :
    ∃ w u W X, StableEvolution D (some A) T c w ξ (.inserted .empty I) W ∧
      StableEvolution D none T c u ξ (.inserted .empty I) X ∧
      ∀ s ≤ T, Ordered P T (W s) (X s) w u := by
  have local_orders : ∀ s ≤ T, (openInterval A).LocalInserts D Wiener T s U d H K ξ I := by
    intro s hs i
    obtain ⟨ε,g,j,b,e,hp,ht,hg,hj,hm,_,hr⟩ := hband i
    exact ⟨ε,g,j,b,e,hp,ht,hg,hj,(hm s hs).1,(hm s hs).2,hr s hs⟩
  have at_end : ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ i, I.time i ω = (s : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval A).V := by
    intro s hs
    exact hsupp.mono fun _ h i hi => h i (hi.le.trans (WithTop.coe_le_coe.mpr hs))
  obtain ⟨X,N,hX⟩ := inserted_cap_states D hu hb hd (openInterval A)
    Wiener Wiener_brownian hξ hk hf at_end local_orders
  refine stable_pair_of_version D hu hb (some A) pc hL hbound hd.pred he hξ hξ
    (.inserted .empty I) (.inserted .empty I) (H := H) (K := K) hk hf ?_ ?_
  · intro i
    obtain ⟨_,g,j,b,e,_,_,hg,hj,hm,ho,_⟩ := hband i
    exact matched_band_order hg hj (hm T le_rfl).1 (hm T le_rfl).2
      (Eventually.of_forall fun k l => ho l k)
  intro s hs
  obtain ⟨hx,hn,hs'⟩ := hX s hs
  exact ⟨X s,N s,hx,hn,fun i => hs'.1.mono fun _ hw => (hw i).1⟩

end SHEUnified.R2
