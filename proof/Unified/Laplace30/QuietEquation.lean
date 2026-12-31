import Unified.Laplace30.LineFeed
import Unified.Laplace30.CellStop
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

open Gaussian Shift.Endpoint
variable {i : ℕ × ℕ}

def stoppedFeed (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (v : Paths.Field Ω) (i : ℕ × ℕ) (p : ℝ × ℝ) :=
  lineFeed H b.ξ γ b.A (stopField (horizon D S v i) (realField v)) p

/-- The only line identity required is the actual pre-jump equation. The
integrand is the stopped coefficient of the given solution, with no unknown
field on other paths. Existence of both proof arguments is proved below. -/
def QuietEquation (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (μ : State) (v : Paths.Field Ω) (i : ℕ × ℕ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab H →
    ∀ (q : PredictableField F (stoppedFeed D S b γ H v i p))
      (j : MemLp (plain (stoppedFeed D S b γ H v i p)) 2 (baseMeasure P)),
    ∀ᵐ ω ∂P, alive (horizon D S v i) p.1 ω →
      D.N ω ((markWindow a S i.1).carrier ∩ {z | z.1 < p.1.toNNReal}) = 0 →
      realField v p.1.toNNReal ω p.2 - lineStart μ.toMeasure p =
        D.predictableIntegral (stamped_pred ((i.1:ℝ)+1) q)
          (stamped_L2 a (by positivity) q j) ω -
        high a ((i.1:ℝ)+1) * average S.area (unmarked (stoppedFeed D S b γ H v i p)) ω

def QuietLineTask (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) : Prop :=
  ∀ (μ : State) (Z : Paths.Process Ω) (v : Paths.Field Ω),
    SchemePath (.marked D) b.scheme γ μ Z v →
    ∀ i, QuietEquation D S b γ H μ v i

theorem stopped_feed_ok (ok : RootAux.Admissible a.val γ) (ht : 0 < H)
    (h : SchemePath (.marked D) b.scheme γ μ Z v) (S : Strip) (i : ℕ × ℕ) :
    (∀ p, PredictableField F (stoppedFeed D S b γ H v i p)) ∧
    (∀ᵐ p ∂volume, MemLp (plain (stoppedFeed D S b γ H v i p)) 2 (baseMeasure P)) := by
  have hp : 0 < a.val := zero_lt_one.trans ok.lower
  have hg := (show (0:ℝ) ≤ 1/a.val by positivity).trans ok.power
  have ha := convex_iff_ordConnected.mpr b.interval
  have hf := real_pred h.data.predictable
  have hs := hf.stopField (horizon_stop hf D S i)
  exact ⟨feed_pred (NNReal.coe_pos.mpr ht) ha hs,
    feed_l2 (NNReal.coe_pos.mpr ht) ha b.pos hg ok.sub.le hs (stoppedLine_finite h H S i).2⟩

theorem quiet_line (ok : RootAux.Admissible a.val γ) (ht : 0 < H)
    (h : SchemePath (.marked D) b.scheme γ μ Z v)
    (q : QuietEquation D S b γ H μ v i) :
    UntilLine D S (show 0 < (i.1:ℝ)+1 by positivity) μ.toMeasure H
      (alive (horizon D S v i)) (stoppedLine H v (horizon D S v i))
      (emit b.A b.ξ γ loc (stoppedLine H v (horizon D S v i))) := by
  obtain ⟨hp,hi⟩ := stopped_feed_ok ok ht h S i
  filter_upwards [hi,q] with p j he
  intro ht'
  unfold stoppedLine
  rw [bind_line]
  refine ⟨_,⟨hp p,j,EventuallyEq.rfl⟩,?_⟩
  filter_upwards [he ht' (hp p) j,read_value D S
    (show 0 < (i.1:ℝ)+1 by positivity) (hp p) j,
    firstMark_before D (markWindow a S i.1)] with ω hw hv hm
  constructor
  · intro hω
    have h₁ : (p.1.toNNReal : WithTop ℝ≥0) ≤ firstMark D (markWindow a S i.1) ω :=
      hω.trans inf_le_left
    exact (congrArg (· - lineStart μ.toMeasure p)
      (stoppedLine_value (v:=v) ht'.1 p.2 hω)).trans
        ((hw hω (hm _ h₁)).trans hv.symm)
  · exact stoppedLine_zero (v:=v) ht'.1 p.2

end Unified.Laplace30.MarkedGrid
