import L43.SignedProof
import L43.WCommon
import L43.ActualTables

/-! The physical Poisson comparison with no analytic assumptions left. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure Unified.Theory11.Restart43
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem zero (hn : ∀ t ω x, 0 ≤ c t ω x) : ZeroOrder D I T U c :=
  zero_from_identities D hu hb hc hn (identity_pair I T)

include hu hb hc in
theorem bounded (hn : ∀ t ω x, 0 ≤ c t ω x) : BoundedOrder D I T U c :=
  bounded_from_identities D hu hb hc hn (identity_pair I T)

include hu hb hc in
theorem finite (hn : ∀ t ω x, 0 ≤ c t ω x) (data : PairData F P I T ξ ν q r) :
    FiniteOrder D I T U c ξ ν q r :=
  unbounded_from_identities D hu hb hc hn (identity_pair I T) data

include hu hb hc in
theorem prior (hn : ∀ t ω x, 0 ≤ c t ω x) (ξ : Law Ω) (B : Inserts F n) :
    PriorComparison D (openInterval I) T U c ξ B :=
  prior_of_pair D hu hb hc hn (identity_pair I T) ξ B

include hu hb hc in
theorem free (hn : ∀ t ω x, 0 ≤ c t ω x) (hx : Measurable[F 0] ξ) (B : Inserts F n) :
    FreePrior D T U c ξ B :=
  free_of_pair D hu hb hc hn (identity_pair (0,1) T) hx B

include hu hb in
theorem density (data : PairData F P I T ξ ν q r)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0)) :
    ∃ u v Y Z,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty q data.left)) Y ∧
      StableEvolution D none T c v ν (originalSources (.density .empty r data.right)) Z ∧
      (∀ S ≤ T, Ordered P T (Y S) (Z S) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν :=
  density_from_identities D hu hb data pc hL hbound (identity_pair I T)

include hu hb in
theorem density_regular (data : PairData F P I T ξ ν 0 q)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0)) :
    ∃ u v X Y,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty 0 data.left)) X ∧
      StableEvolution D none T c v ν (originalSources (.density .empty q data.right)) Y ∧
      (∀ s ≤ T, Ordered P T (X s) (Y s) u v) ∧ X 0 =ᵐ[P] ξ ∧ Y 0 =ᵐ[P] ν ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Regular45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X) :=
  fixed_regular D hu hb data pc hL hbound (fun _ _ h hn => bounded D hu hb h hn)

include hu hb in
theorem tables (B : Inserts F n) (B' : Inserts F j)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hs : ∀ᵐ ω ∂P, ∀ i, B.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(B.mass i ω).toMeasure, x ∈ (openInterval I).V)
    (hi : under P ξ ν) (ho : OrderedImpulses P T B B') :
    ∃ w u W X, StableEvolution D (some I) T c w ξ (.inserted .empty B) W ∧
      StableEvolution D none T c u ν (.inserted .empty B') X ∧
      ∀ s ≤ T, Ordered P T (W s) (X s) w u :=
  ordered_tables D hu hb B B' I pc hL hbound hx hy hs hi ho (identity_pair I T)

end Unified.Theory11.Signed43
