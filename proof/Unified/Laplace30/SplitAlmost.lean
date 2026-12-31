import Unified.Laplace30.SingleRead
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

variable {ok : RootAux.Admissible a.val γ} {H : ℝ≥0}

/-- The exceptional set is allowed to depend on both μ and k. -/
def LineAlmost (D : Stable.MarkedPRM a P F) (b : Strong.Fixed a.val)
    (ok : RootAux.Admissible a.val γ) (T H : ℝ≥0) (U : State → Paths.Process Ω) : Prop :=
  ∀ (μ : State) (k : ℕ), ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (T:ℝ) (H:ℝ) →
    ∀ S : Strip, DualOrder.StripsFor b ok t.toNNReal S →
      Nonempty (DualOrder.LineRow34 D S μ t.toNNReal b.A b.ξ γ b.interval.convex b.pos
        ((div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power)
        ok.sub.le (U μ t.toNNReal) k)

def MeshAlmost (D : Stable.MarkedPRM a P F) (b : Strong.Fixed a.val)
    (ok : RootAux.Admissible a.val γ) (T H : ℝ≥0) : Prop :=
  ∀ (μ : State) (k : ℕ), ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (T:ℝ) (H:ℝ) →
    ∀ S : Strip, DualOrder.StripsFor b ok t.toNNReal S →
      Nonempty (DualOrder.MeshRow34 D S μ t.toNNReal b.A b.ξ γ b.interval.convex b.pos
        ((div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power)
        ok.sub.le k)

def ReadAlmost (D : Stable.MarkedPRM a P F) (b : Strong.Fixed a.val)
    (ok : RootAux.Admissible a.val γ) (T H : ℝ≥0) (U : State → Paths.Process Ω) : Prop :=
  ∀ μ : State, ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (T:ℝ) (H:ℝ) →
    SingleRead D b ok t.toNNReal μ (U μ t.toNNReal)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem read_almost (line : LineAlmost D b ok T H U) (mesh : MeshAlmost D b ok T H) :
    ReadAlmost D b ok T H U := by
  intro μ
  filter_upwards [ae_all_iff.mpr (line μ),ae_all_iff.mpr (mesh μ)] with t l c
  intro ht
  obtain ⟨S,hs⟩ := DualOrder.strips_for b ok t.toNNReal
  exact ⟨S,hs,fun k => DualOrder.matching_rows.mpr ⟨l k ht S hs,c k ht S hs⟩⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem line_almost (h : ∀ t : ℝ≥0, T < t → t < H → DualOrder.LineTask D b ok t U) :
    LineAlmost D b ok T H U := by
  intro μ k
  filter_upwards with t
  intro ht S hs
  have he := Real.coe_toNNReal t (T.coe_nonneg.trans ht.1.le)
  exact h t.toNNReal (NNReal.coe_lt_coe.mp (by rw [he]; exact ht.1))
    (NNReal.coe_lt_coe.mp (by rw [he]; exact ht.2)) S hs μ k

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mesh_almost (h : ∀ t : ℝ≥0, T < t → t < H → DualOrder.MeshTask D b ok t) :
    MeshAlmost D b ok T H := by
  intro μ k
  filter_upwards with t
  intro ht S hs
  have he := Real.coe_toNNReal t (T.coe_nonneg.trans ht.1.le)
  exact h t.toNNReal (NNReal.coe_lt_coe.mp (by rw [he]; exact ht.1))
    (NNReal.coe_lt_coe.mp (by rw [he]; exact ht.2)) S hs μ k

end Unified.Laplace30.MarkedGrid
