import L44.Absorb
import L44.ZeroPair

/-! Common comparison from deterministic signed identities. The same
two identities are used for empty and nonempty density input and all
physical realizations, with or without initial moment bounds. -/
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

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

open Unified.Theory10.Window (stable45 Root45)
open Unified.Theory11.Merge43 (Backward)

/-- Deterministic, single-domain targets, independent of the noise,
the probability space, the multiplier, and the cutoff window. -/
def SignedIdentity (K : RowK) (B : TestFamily) (T : ℝ≥0) :=
  ∀ d, 0 < d → PathIdentity K B T d 0

def IdentityPair (I : ℝ × ℝ) (T : ℝ≥0) :=
  SignedIdentity ((openInterval I).density Wiener) ((openInterval I).test Wiener) T ∧
    SignedIdentity freeK heatTest T

include hu hb hc in
theorem killed_variation (hq : Density F P T q)
    (h : SignedIdentity ((openInterval I).density Wiener) ((openInterval I).test Wiener) T) :
    Variation D ((openInterval I).density Wiener) ((openInterval I).test Wiener) T U L c q := by
  let V := openInterval I
  obtain ⟨θ,hr⟩ := raw_killed_rows V T
  have hb' : RingBound (V.test Wiener) := fun S E he =>
    ⟨(ring_tests I S he).fm,(ring_tests I S he).fb⟩
  refine variation_of_path D hu hb hc hq ⟨θ,hr⟩ (before_killed _) ?_
  intro d hd
  exact ae_of_all _ fun _ => (h d hd).absorb hd hr (spread_killed V hd T) hb'

include hu hb hc in
theorem free_variation (hq : Density F P T q) (h : SignedIdentity freeK heatTest T) :
    Variation D freeK heatTest T U L c q := by
  obtain ⟨θ,hr⟩ := raw_rows T
  have hb' : RingBound heatTest := fun S E he =>
    ⟨heatTest_meas S (one_test (ring_meas he)).1,
      heatTest_bound S (one_test (ring_meas he)).1 (one_bound E)⟩
  refine variation_of_path D hu hb hc hq ⟨θ,hr⟩ before_free ?_
  intro d hd
  exact ae_of_all _ fun _ => (h d hd).absorb hd hr (spread_free hd T) hb'

include hu hb hc in
theorem empty_from_identities (h : IdentityPair I T) : EmptyVariation D I T U L c := by
  have hz : Density F P T 0 := ⟨measurable_const,fun _ _ _ => measurable_const,
    ae_of_all _ fun _ => by simp⟩
  exact ⟨killed_variation D hu hb hc hz h.1,free_variation D hu hb hc hz h.2⟩

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem zero_from_identities (hn : ∀ t ω x, 0 ≤ c t ω x) (h : IdentityPair I T) :
    ZeroOrder D I T U c :=
  zero_pair D hu hb hc hn (empty_from_identities D hu hb hc h)

include hu hb hc in
theorem bounded_from_identities (hn : ∀ t ω x, 0 ≤ c t ω x) (h : IdentityPair I T) :
    BoundedOrder D I T U c :=
  bounded_of_variation D hu hb hc hn
    (fun _ hq => killed_variation D hu hb hc hq h.1)
    (fun _ hq => free_variation D hu hb hc hq h.2)

include hu hb hc in
theorem unbounded_from_identities (hn : ∀ t ω x, 0 ≤ c t ω x) (h : IdentityPair I T)
    (data : PairData F P I T ξ ν q r) : FiniteOrder D I T U c ξ ν q r :=
  finite_of_variation D hu hb hc hn data (killed_variation D hu hb hc data.left h.1)
    (free_variation D hu hb hc data.right h.2)

include hu hb in
theorem density_from_identities (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (h : IdentityPair I T) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν :=
  original_stable_density D hu hb data pc hL hbound fun _ _ hm hn =>
    bounded_from_identities D hu hb hm hn h

include hu hb hc in
theorem empty_expansion_from_identities {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
    (hp : Plan G steps T) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y) (base : IdentityPair (0,1) T)
    (small : ∀ z ∈ steps, IdentityPair z.domain z.length) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧
      Run D G steps T U c u v ξ X Y ∧ Run D (canonicalGraph G steps) steps T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Backward P F (stable45 D) G steps T c u v ξ ν X Y) :=
  no_source_of_variation D hu hb hc hp hx hy h0 hs hn (empty_from_identities D hu hb hc base)
    fun z hz => empty_from_identities _ hu hb (later_multiplier z.cut hc) (small z hz)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.zero_from_identities
#print axioms Unified.DotTakeover.L44.bounded_from_identities
#print axioms Unified.DotTakeover.L44.unbounded_from_identities
#print axioms Unified.DotTakeover.L44.density_from_identities
#print axioms Unified.DotTakeover.L44.empty_expansion_from_identities
