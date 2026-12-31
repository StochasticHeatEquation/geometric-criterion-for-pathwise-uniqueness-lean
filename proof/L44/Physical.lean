import L44.Recovery
import L44.Past

/-! Public density-source bridge. The separate finite comparison and
Picard inputs are stated entirely in terms of the original driver and
the original two inputs. No limiting order or terminal measure is supplied. -/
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

def PicardBands (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : Fields Ω) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ h : Fields Ω, ValidCut ε (i+1 : ℝ) ∧
    (∀ j, Band D A T U (ε j) (i+1 : ℝ) c (h j) G) ∧ FieldLimit F P T h (K i)

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem chain_of_picard {A : Heat} {G : Ω → ℝ × ℝ → ℝ}
    (hp : PicardBands D A T U c G K) : Chain D A T U c G K := by
  refine ⟨Theory11.caps_of_bands D hu hb A hc ?_,hp⟩
  intro i
  obtain ⟨ε,g,he,hg,hf⟩ := hp i
  exact ⟨ε,g,he.1,he.2.2,hf,fun j => (hg j).2.2⟩

/-- The only unrestricted convergence input on the left is a pathwise
L² field limit in probability, for arbitrary lower cutoffs. The right
side may provide just one family per integer upper cap. -/
def Limits (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ ν : Law Ω) (q r : Emission Ω) : Prop :=
  let G := (openInterval I).initial Wiener ξ + (openInterval I).source Wiener q
  Solvable D (stableHeat (some I)) T U c G ∧
  (∃ K, BandLimits D (stableHeat (some I)) T U c G K) ∧
  ∃ H, PicardBands D freeHeat T U c (startFlow ν + sourceFlow r) H

include hu hb hc in
theorem compare_ordered_inputs (data : PairData F P I T ξ ν q r)
    (hf : FiniteOrder D I T U c ξ ν q r) (hl : Limits D I T U c ξ ν q r) :
    ∃ K H, Chain D (stableHeat (some I)) T U c
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K ∧
      Chain D freeHeat T U c (startFlow ν + sourceFlow r) H ∧
      KilledLayers D I T U c ξ ν q r K H ∧
      ∀ S ≤ T, ∃ X N, RecoveredPair D hu hb I T S c ξ ν q r K H X N ∧
        Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
          (patch (capTime D hu hb) K) (patch (capTime D hu hb) H) := by
  obtain ⟨hs,⟨K,hK⟩,H,hH⟩ := hl
  have left : PicardBands D (stableHeat (some I)) T U c
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K := by
    intro i
    obtain ⟨ε,_,he,_⟩ := hH i
    choose g hg using fun j => hs _ _ (he.1 j) (he.2.1 j)
    exact ⟨ε,g,he,hg,hK i ε he g hg⟩
  have l := chain_of_picard D hu hb hc left
  have f := chain_of_picard D hu hb hc hH
  exact ⟨K,H,l,f,killed_order_unbounded_data D hu hb hc data hs l.caps hK f
    hf⟩

include hu hb hc in
theorem compare_inputs (data : PairData F P I T ξ ν q r)
    (hsmall : BoundedBands D I T U c) (hl : Limits D I T U c ξ ν q r) :
    ∃ K H, Chain D (stableHeat (some I)) T U c
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K ∧
      Chain D freeHeat T U c (startFlow ν + sourceFlow r) H ∧
      KilledLayers D I T U c ξ ν q r K H ∧
      ∀ S ≤ T, ∃ X N, RecoveredPair D hu hb I T S c ξ ν q r K H X N ∧
        Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
          (patch (capTime D hu hb) K) (patch (capTime D hu hb) H) :=
  compare_ordered_inputs D hu hb hc data (finite_order_of_layers D hu hb hc data hsmall) hl

include hu hb in
theorem stable_density_comparison (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (small : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      BoundedBands D I T U d)
    (limits : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      Limits D I T U d ξ ν q r) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν := by
  rcases eq_or_ne T 0 with ht|ht
  · subst T
    exact zero_density_comparison D pc (some I) data.x data.y data.left data.right
      data.support data.start
  have ht' : 0 < T := bot_lt_iff_ne_bot.mpr ht
  obtain ⟨d,hd,hn,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨K,H,hK,hH,hl,_⟩ := compare_inputs D hu hb hd data
    (small ht' d hd hn) (limits ht' d hd hn)
  obtain ⟨u,v,Y,Z,hY,hZ,ho⟩ :=
    density_pair_from_layers D hu hb data pc hL hbound hd he hK.caps hH hl
  refine ⟨u,v,Y,Z,hY,hZ,ho,opening_state_eq D hY ?_,opening_state_eq D hZ ?_⟩
  · intro φ _ _ _
    exact opening_density_read (T := T) (F := F) (some I) q data.left.meas
      ((ae_restrict_mem (μ := timeSpace) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun p hp => data.left.known p.1 hp.1.2 p.2) data.support φ
  intro φ _ _ _
  exact opening_density_read (T := T) (F := F) (ξ := ν) none r data.right.meas
    ((ae_restrict_mem (μ := timeSpace) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun p hp => data.right.known p.1 hp.1.2 p.2) (by simp [spatialDomain]) φ

end Unified.DotTakeover.L44
