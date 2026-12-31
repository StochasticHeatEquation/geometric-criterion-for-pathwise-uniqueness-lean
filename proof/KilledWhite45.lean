import KilledShift45

/-! A terminal reading on the shifted filtration suffices on each
piece. There is no extra absolute-time equation in the hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable [F.IsComplete P] [F.IsRightContinuous]

/-- The actual shifted test for one cut. The start is the preceding
endpoint, and the field is the restriction of the actual joined field. -/
def WhiteCut45 (W : WhiteNoise P F) (z : Stage) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Law Ω) : Prop :=
  ∀ s ∈ Ioc 0 z.length, ∀ φ : ℝ → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    ∃ I, WhiteRead45 (Shift.white W z.cut) (integrand45 s (later z.cut c) (later z.cut u)
      ((openInterval z.domain).test Wiener s φ)) I ∧
      ∀ᵐ ω ∂P, evaluate (X (z.cut+s)) φ ω =
        massRead ((openInterval z.domain).test Wiener s φ) 0 (X z.cut ω) + I s ω

theorem WhiteCut45.step (g : WhiteCut45 W z c u X) (hz : z.last ≤ T)
    (pc : PredictableField F c) (pu : PredictableField F u)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    Step45 P (WhiteRead45 W) c u X z.cut z.last (openInterval z.domain) := by
  intro t ht φ hm hb
  obtain ⟨s,es⟩ := exists_add_of_le ht.1.le
  subst t
  have hpos : 0 < s := by simpa using ht.1
  have hle : s ≤ z.length := le_of_add_le_add_left ht.2
  let V := openInterval z.domain
  obtain ⟨J,hj,_⟩ := white_exists45 W pc pu (V.test_meas Wiener _ hm)
    (V.test_bound Wiener _ hb) (ht.2.trans hz) ho hr
  obtain ⟨K,hk,h0⟩ := white_segment45 hj z.cut
  refine ⟨K,hk,?_⟩
  obtain ⟨I,hi,he⟩ := g s ⟨hpos,hle⟩ φ hm hb
  rw [← segment_shift45] at hi
  filter_upwards [he,h0,white_relative45 hk hi] with ω hw hω hI
  rw [hw,shift_reference,hI s,hω,Pi.zero_apply,sub_zero]

theorem Plan.white_shifted45 (hp : Plan G r T)
    (localTests : ∀ z ∈ r, WhiteCut45 W z c u X)
    (hx : Measurable[F 0] ξ) (ha : Adapted F X) (h0 : X 0 =ᵐ[P] ξ)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (pu : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    ∃ A, Checked45 P F (WhiteRead45 W) G r T c u ξ X A :=
  hp.white_checked45 (fun z hz => (localTests z hz).step (hp.le hz) pc pu ho hr)
    hx ha h0 hs pc pu hi ho hr

end Unified.DotTakeover.L44
