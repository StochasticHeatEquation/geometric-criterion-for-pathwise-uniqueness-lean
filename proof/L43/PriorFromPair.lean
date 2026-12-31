import L43.FrontSigned

/-! The only analytic input in these two reductions is the very same
deterministic signed identity as for zero-density stable comparison. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

variable [F.IsComplete P] [F.IsRightContinuous] {O : ℝ × ℝ}

include hu hb hc in
theorem prior_of_pair (hn : ∀ t ω x, 0 ≤ c t ω x)
    (h : IdentityPair O T) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :
    PriorComparison D (openInterval O) T U c ξ I := by
  let V := openInterval O
  have hK : RingBound (V.test Wiener) := fun S E he =>
    ⟨(ring_tests O S he).fm,(ring_tests O S he).fb⟩
  have hF : RingBound heatTest := fun S E he =>
    ⟨(ring_tests O S he).gm,(ring_tests O S he).gb⟩
  intro i k j b e bx ex
  have hd := lower_pos j
  have hm := lower_lt i j
  have hx := table_of_physical D hu hb hc hd hm (V.density_meas Wiener)
    (killed_atom V) (I := I.limit k) (ξ := ξ) bx
  have hy := table_of_physical D hu hb hc hd hm free_meas free_atom
    (I := I.limit k) (ξ := ξ) ex
  obtain ⟨hl,rx⟩ := front_of_signed D hu hb hc hd bx.1 bx.2.1 (raw_killed_rows V T)
    (fun _ hd => ⟨_,spread_killed V hd T⟩) (before_killed V) hK h.1 hx
  obtain ⟨hr,ry⟩ := front_of_signed D hu hb hc hd ex.1 ex.2.1 (raw_rows T)
    (fun _ hd => ⟨_,spread_free hd T⟩) before_free hF h.2 hy
  exact closed_batch D hu hb hc hd hn bx.1 ex.1 ex.2.1 hl hr rx ry

include hu hb hc in
theorem free_of_pair (hn : ∀ t ω x, 0 ≤ c t ω x)
    (h : IdentityPair O T) (hξ : Measurable[F 0] ξ) (I : Inserts F n) :
    FreePrior D T U c ξ I :=
  free_prior_of_killed D hu hb hc hξ (prior_of_pair D hu hb hc hn h ξ I)

include hu hb in
theorem needs_of_pair (h : IdentityPair O T) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :
    NeedsPrior D O T U c L ξ I :=
  fun _ hp hn _ => prior_of_pair D hu hb hp hn h ξ I

include hu hb in
theorem positive_of_pair (h : IdentityPair O T)
    (hξ : Measurable[F 0] ξ) (I : Inserts F n) :
    NeedsPositive D T U c L ξ I :=
  fun _ hp hn _ => free_of_pair D hu hb hp hn h hξ I

end Unified.Theory11.BandClosure
