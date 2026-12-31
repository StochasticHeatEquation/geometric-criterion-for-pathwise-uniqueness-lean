import L44.Inputs

/-! Recover *different* ordered inputs on the two domains. The existing
Window.both_density specializes both inputs to the same start and source.
Here the right ring formula uses ν,r and the left one uses ξ,q. -/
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
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

def KilledLayers (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ ν : Law Ω) (q r : Emission Ω) (K H : Fields Ω) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ g h : Fields Ω,
    ValidCut ε (i+1 : ℝ) ∧ FieldLimit F P T g (K i) ∧ FieldLimit F P T h (H i) ∧
    (∀ j, stripOrder P T (g j) (h j)) ∧
    ∀ S ≤ T, (openInterval I).RawOrder D Wiener S U ε (i+1 : ℝ) c g h
      (densityStart S ((openInterval I).test Wiener S) ξ q)
      (densityStart S (heatTest S) ν r)

/-- Use the very cutoff sequence and right representatives of the free
chain. Both conclusions then apply to exactly the same pair of fields. -/
theorem killed_layers_from_band_pairs
    (hs : Solvable D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hl : BandLimits D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K)
    (hr : Chain D freeHeat T U c (startFlow ν + sourceFlow r) H)
    (ho : FiniteOrder D I T U c ξ ν q r) :
    KilledLayers D I T U c ξ ν q r K H := by
  intro i
  obtain ⟨ε,h,hε,hh,he⟩ := hr.bands i
  choose g hg using fun j => hs _ _ (hε.1 j) (hε.2.1 j)
  have hp (j : ℕ) := ho _ _ (hε.1 j) (hε.2.1 j) (g j) (h j) (hg j) (hh j)
  refine ⟨ε,g,h,hε,hl i ε hε g hg,he,fun j => (hp j).1,?_⟩
  intro S hS E hE j _
  exact (hp j).2 S hS E hE

theorem band_limit_field_order (hl : KilledLayers D I T U c ξ ν q r K H) (i : ℕ) :
    stripOrder P T (K i) (H i) := by
  obtain ⟨_,_,_,_,hg,hh,ho,_⟩ := hl i
  exact band_field_order hg hh (Eventually.of_forall ho)

theorem density_band_data (hl : KilledLayers D I T U c ξ ν q r K H) (hS : S ≤ T) :
    (openInterval I).BandData D Wiener T S U c K H
      (densityStart S ((openInterval I).test Wiener S) ξ q)
      (densityStart S (heatTest S) ν r) := by
  intro i
  obtain ⟨ε,g,h,hε,hg,hh,_,hr⟩ := hl i
  exact ⟨ε,g,h,hε.1,hε.2.2,hg,hh,hr S hS⟩

def RecoveredPair (I : ℝ × ℝ) (T S : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ ν : Law Ω) (q r : Emission Ω) (K H : Fields Ω) (X N : Measures Ω) : Prop :=
  let V := openInterval I
  CapFormulas D S U c K X (V.test Wiener S) (densityStart S (V.test Wiener S) ξ q) ∧
  CapFormulas D S U c H N (heatTest S) (densityStart S (heatTest S) ν r) ∧
  V.Supported P X N (capTime D hu hb) S ∧
  Realized D hu hb (stableHeat (some I)) T S c K X (V.initial Wiener ξ + V.source Wiener q)
    (V.test Wiener S) (densityStart S (V.test Wiener S) ξ q) ∧
  Realized D hu hb freeHeat T S c H N (startFlow ν + sourceFlow r)
    (heatTest S) (densityStart S (heatTest S) ν r)

variable [F.IsComplete P] [F.IsRightContinuous]

include hc in
theorem compare_band_inputs (data : PairData F P I T ξ ν q r)
    (hk : ∀ i : ℕ, Capped D (stableHeat (some I)) T U (i+1 : ℝ) c (K i)
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hr : Chain D freeHeat T U c (startFlow ν + sourceFlow r) H)
    (hl : KilledLayers D I T U c ξ ν q r K H) (hS : S ≤ T) :
    ∃ X N, RecoveredPair D hu hb I T S c ξ ν q r K H X N := by
  let V := openInterval I
  have h := density_band_data D hl hS
  obtain ⟨N,_,hN⟩ := free_caps D hu hb hc hS
    (known_density (regular_heat S) hS data.y data.right) (V.positive_bands D Wiener h)
  have right := density_state D hu hb hc hS data.y data.right hr.caps hN
  obtain ⟨X,hX,supp,left⟩ := V.recover_density D hu hb hc Wiener Wiener_brownian hS
    data.x data.left hk (V.all_ring_orders D hu hb hc Wiener hS hN h)
  exact ⟨X,N,hX,hN,supp,left,right⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem patched_order {X N : Measures Ω}
    (hl : KilledLayers D I T U c ξ ν q r K H)
    (hp : RecoveredPair D hu hb I T S c ξ ν q r K H X N) :
    Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
      (patch (capTime D hu hb) K) (patch (capTime D hu hb) H) :=
  patch_order D hu hb (fun i => hp.2.2.1.1.mono fun _ hw _ => (hw i).1)
    (fun i => (band_limit_field_order D hl i).mono fun _ hw => hw.mono fun _ hw' _ => hw')

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem given_full_order_of_bands {X N : Measures Ω} {Y Z : Law Ω}
    (hl : KilledLayers D I T U c ξ ν q r K H)
    (hp : RecoveredPair D hu hb I T S c ξ ν q r K H X N)
    (hu' : Full D (stableHeat (some I)) T U c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hy : FullFormulas D S U c u Y ((openInterval I).test Wiener S)
      (densityStart S ((openInterval I).test Wiener S) ξ q))
    (hv : Full D freeHeat T U c v (startFlow ν + sourceFlow r))
    (hz : FullFormulas D S U c v Z (heatTest S) (densityStart S (heatTest S) ν r)) :
    Ordered P T Y Z u v ∧ (∀ᵐ ω ∂P, ∀ᵐ y ∂(Y ω).toMeasure, y ∈ (openInterval I).V) := by
  have l := hp.2.2.2.1.2.2.2 u Y hu' hy
  have mind := hp.2.2.2.2.2.2.2 v Z hv hz
  constructor
  · filter_upwards [patched_order D hu hb hl hp,l,mind] with ω h h1 h2
    refine ⟨by rw [← h1.1,← h2.1]; exact h.1,?_⟩
    filter_upwards [h.2,h1.2,h2.2] with p e e1 e2
    rw [← e1,← e2]
    exact e
  filter_upwards [l,hp.2.2.1.2] with ω e hs
  rw [← e.1]
  exact hs.2

include hc in
/-- The outer choices are common to the entire horizon. There is no
uncountable intersection of terminal almost-sure assertions. -/
theorem killed_order_unbounded_data (data : PairData F P I T ξ ν q r)
    (hs : Solvable D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hk : ∀ i : ℕ, Capped D (stableHeat (some I)) T U (i+1 : ℝ) c (K i)
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hl : BandLimits D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K)
    (hr : Chain D freeHeat T U c (startFlow ν + sourceFlow r) H)
    (ho : FiniteOrder D I T U c ξ ν q r) :
    KilledLayers D I T U c ξ ν q r K H ∧
    ∀ S ≤ T, ∃ X N, RecoveredPair D hu hb I T S c ξ ν q r K H X N ∧
      Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
        (patch (capTime D hu hb) K) (patch (capTime D hu hb) H) := by
  have h := killed_layers_from_band_pairs D hs hl hr ho
  refine ⟨h,?_⟩
  intro S hS
  obtain ⟨X,N,hp⟩ := compare_band_inputs D hu hb hc data hk hr h hS
  exact ⟨X,N,hp,patched_order D hu hb h hp⟩

include hu hb in
/-- Cap-to-full passage uses the actual chosen multiplier version d.
Return to the original c and its uncut (univ) driver before comparing. -/
theorem density_pair_from_layers (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {d : ℝ≥0 → Ω → ℝ → ℝ} (hd : Multiplier F U d L) (he : SameCoefficient P T U c U d)
    (hk : ∀ i : ℕ, Capped D (stableHeat (some I)) T U (i+1 : ℝ) d (K i)
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hr : Chain D freeHeat T U d (startFlow ν + sourceFlow r) H)
    (hl : KilledLayers D I T U d ξ ν q r K H) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      ∀ S ≤ T, Ordered P T (Y S) (Z S) u v := by
  refine stable_pair_of_version D hu hb (some I) pc hL hbound hd.pred he data.x data.y
    (.density .empty q data.left) (.density .empty r data.right) (H := K) (K := H)
    hk hr.caps (band_limit_field_order D hl) ?_
  intro S hS
  obtain ⟨X,N,hp⟩ := compare_band_inputs D hu hb hd data hk hr hl hS
  exact ⟨X,N,hp.1,hp.2.1,fun i => hp.2.2.1.1.mono fun _ h => (h i).1⟩

end Unified.DotTakeover.L44
