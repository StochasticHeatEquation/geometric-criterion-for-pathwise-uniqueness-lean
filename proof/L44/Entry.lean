import L44.Expand
import L44.Flows

/-! Stable comparison with the remaining finite-order input isolated.
No assumption supplies a solution, a cap, a limit, or an endpoint. -/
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



def BoundedOrder (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (ξ ν : Law Ω) (q r : Emission Ω), PairData F P I T ξ ν q r →
    ∀ k : ℕ, Limited P T k ξ q → Limited P T k ν r →
      FiniteOrder D I T U c ξ ν q r

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem solutions (data : PairData F P I T ξ ν q r) :
    Solvable D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) ∧
    Solvable D freeHeat T U c (startFlow ν + sourceFlow r) := by
  obtain ⟨⟨X⟩,⟨Y⟩⟩ := budgets data (bounded_flows I T)
  exact ⟨(chain_budget D hu hb hc (stable_heat_restricts (some I)) X).1,
    (chain_budget D hu hb hc free_heat_restricts Y).1⟩

include hu hb hc in
theorem bands (ord : BoundedOrder D I T U c) : BoundedBands D I T U c := by
  intro ξ ν q r data k hx hy M δ hd hm
  obtain ⟨l,f⟩ := solutions D hu hb hc data
  obtain ⟨x,hx'⟩ := l M δ hd hm
  obtain ⟨y,hy'⟩ := f M δ hd hm
  exact ⟨x,y,hx',hy',ord ξ ν q r data k hx hy M δ hd hm x y hx' hy'⟩

include hu hb hc in
theorem density_band_pair_realization (data : PairData F P I T ξ ν q r)
    (ord : BoundedOrder D I T U c) :
    ∃ K H, Chain D (stableHeat (some I)) T U c
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K ∧
      Chain D freeHeat T U c (startFlow ν + sourceFlow r) H ∧
      KilledLayers D I T U c ξ ν q r K H ∧
      ∀ S ≤ T, ∃ X N, RecoveredPair D hu hb I T S c ξ ν q r K H X N ∧
        Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
          (patch (capTime D hu hb) K) (patch (capTime D hu hb) H) :=
  compare_inputs D hu hb hc data (bands D hu hb hc ord) (density_limits D hu hb hc data)

include hu hb hc in
theorem original_full_order (data : PairData F P I T ξ ν q r)
    (ord : BoundedOrder D I T U c) (hS : S ≤ T) {Y Z : Law Ω}
    (hu' : Full D (stableHeat (some I)) T U c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hy : FullFormulas D S U c u Y ((openInterval I).test Wiener S)
      (densityStart S ((openInterval I).test Wiener S) ξ q))
    (hv : Full D freeHeat T U c v (startFlow ν + sourceFlow r))
    (hz : FullFormulas D S U c v Z (heatTest S) (densityStart S (heatTest S) ν r)) :
    Ordered P T Y Z u v ∧ onWindow P Y I := by
  obtain ⟨_,_,_,_,hl,h⟩ := density_band_pair_realization D hu hb hc data ord
  obtain ⟨_,_,hp,_⟩ := h S hS
  exact given_full_order_of_bands D hu hb hl hp hu' hy hv hz

include hu hb in
theorem original_stable_density (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (small : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      BoundedOrder D I T U d) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν :=
  stable_density_comparison D hu hb data pc hL hbound
    (fun ht d hd hn => bands D hu hb hd (small ht d hd hn))
    (fun _ _ hd _ => density_limits D hu hb hd data)

def ZeroOrder (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (ξ ν : Law Ω), PairData F P I T ξ ν 0 0 →
    ∀ k : ℕ, Limited P T k ξ 0 → Limited P T k ν 0 →
      FiniteOrder D I T U c ξ ν 0 0

include hu hb hc in
theorem finite_zero (data : PairData F P I T ξ ν 0 0) (small : ZeroOrder D I T U c) :
    FiniteOrder D I T U c ξ ν 0 0 := by
  apply order_from_layers D hu hb hc data
  intro k M δ hd hm
  have hd' := layer_data data k
  have h' := bounded_pair data k
  have hz (σ : Ω → ℝ≥0) : clip σ (0 : Emission Ω) = 0 := by
    funext p
    simp [clip]
  dsimp only at hd' h' ⊢
  simp only [hz] at hd' h' ⊢
  obtain ⟨l,f⟩ := solutions D hu hb hc hd'
  obtain ⟨x,hx⟩ := l M δ hd hm
  obtain ⟨y,hy⟩ := f M δ hd hm
  exact ⟨x,y,hx,hy,small _ _ hd' k h'.1 h'.2 M δ hd hm x y hx hy⟩

include hu hb hc in
theorem expanded {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {Y : ℝ≥0 → Law Ω}
    (plan : Plan G steps T) (hx : Measurable[F 0] ξ) (hy : Adapted F Y)
    (h0 : under P ξ (Y 0)) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (whole : ∀ z ∈ steps, Whole (Shift.prm D z.cut) z.length U
      (later z.cut c) (later z.cut v) (later z.cut Y))
    (small : ∀ z ∈ steps, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c)) :
    ∃ u X, Run D G steps T U c u v ξ X Y := by
  refine killed_jump_expanded_realization D hu hb hc plan hx hy h0 hs fun z hz =>
    ⟨whole z hz,fun η d => ?_⟩
  exact finite_zero (Shift.prm D z.cut) hu hb (later_multiplier z.cut hc) d (small z hz)

end Unified.DotTakeover.L44
