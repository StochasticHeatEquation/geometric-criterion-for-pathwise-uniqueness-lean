import Unified.Laplace30.OrderWeak
import MarkedOccupy
import CappedMild

/-! Use the original system on the supplied marked PRM for every
nonnegative initial vector. No state cap or law replacement is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory11 (Forever)
open Theory12 (sites seed zeroOutside)
open Theory12.DC30 (markedModel marked_at_vector marked_cell_data JumpGrid OnMarkedGrids
  jumpTerminal Tests Strip CoversActive CappedMild)
open Unified.Laplace30.DualOrder.Lattice (Profile cone Evolution)
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {γ : ℝ}
    {b : Fixed δ.val} {a : Admissible δ.val γ}
    {T : ℝ≥0} {Y : GridFamily Ω} {μ : State} {U : State → Paths.Process Ω}

abbrev jumpModel (b : Fixed δ.val) (a : Admissible δ.val γ) (k : ℕ) :=
  markedModel b.A (Nat.succ_pos (k+1)) b.pos
    ((div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power) a.sub.le

def MarkedGrids (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val)
    (a : Admissible δ.val γ) (Y : GridFamily Ω) : Prop :=
  ∀ k x, x ∈ cone (domain k) → ∃ Z : Ω → Theory11.Path (domain k),
    Forever (jumpModel b a k) N (fun _ => 0) (fun _ => vector k x) Z ∧
    Y k x = Theory13.DC30.cells (fun t ω => Z ω t)

theorem marked_grids_exist (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val)
    (a : Admissible δ.val γ) : ∃ Y, MarkedGrids N b a Y := by
  have H (k : ℕ) (x : Profile) : ∃ X : ℝ → Ω → Profile, x ∈ cone (domain k) →
      ∃ Z : Ω → Theory11.Path (domain k),
        Forever (jumpModel b a k) N (fun _ => 0) (fun _ => vector k x) Z ∧
        X = Theory13.DC30.cells (fun t ω => Z ω t) := by
    by_cases hx : x ∈ cone (domain k)
    · obtain ⟨Z,hZ,_⟩ := marked_at_vector N (jumpModel b a k) (vector k x)
        (fun i => hx i.val i.property)
      exact ⟨_,fun _ => ⟨Z,hZ,rfl⟩⟩
    exact ⟨0,fun f => (hx f).elim⟩
  choose Y hY using H
  exact ⟨Y,hY⟩

theorem jump_active (b : Fixed δ.val) (a : Admissible δ.val γ) (k : ℕ) (i : domain k) :
    (jumpModel b a k).e i = activity b.A k i.val := by
  change Theory12.DC30.activeSites (k+2) b.A i = _
  simp only [Theory12.DC30.activeSites,activity,mesh,Set.indicator]

/-- One-system Dynkin formula on the uncut marked path. -/
def MarkedDynkin (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val)
    (a : Admissible δ.val γ) (T : ℝ≥0) : Prop :=
  ∀ k x, x ∈ cone (domain k) → ∀ Z : Ω → Theory11.Path (domain k),
    Forever (jumpModel b a k) N (fun _ => 0) (fun _ => vector k x) Z →
    let X := Theory13.DC30.cells (fun t ω => Z ω t)
    ∀ w ∈ cone (domain k), ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    (∫ r in Ioc s t, ∫ ω, Theory13.action (domain k) (mesh k) δ.val (activity b.A k)
      (Theory13.exponent b.ξ γ δ.val) (X r ω) w ∂P) =
      (∫ ω, Theory13.laplace (domain k) (mesh k) (X t ω) w ∂P) -
        ∫ ω, Theory13.laplace (domain k) (mesh k) (X s ω) w ∂P

theorem MarkedGrids.evolution (h : MarkedGrids N b a Y) (dyn : MarkedDynkin N b a T) :
    GridEvolution P b γ T Y := by
  intro k
  constructor
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := h k x hx
    rw [eq]
    exact (marked_cell_data (fun i => hx i.val i.property) hz T).1
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := h k x hx
    rw [eq]
    refine ae_of_all _ fun ω => ?_
    rw [(marked_cell_data (fun i => hx i.val i.property) hz T).2.2.1 ω]
    funext i
    by_cases hi : i ∈ domain k <;> simp [zeroOutside,Theory13.ext0,hi]
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := h k x hx
    rw [eq]
    exact (marked_cell_data (fun i => hx i.val i.property) hz T).2.1.forward _ _ _ _
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := h k x hx
    rw [eq]
    exact dyn k x hx Z hz

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem MarkedGrids.at_start (h : MarkedGrids N b a Y) (μ : State) (T : ℝ≥0) :
    ∃ Z : JumpGrid Ω,
      OnMarkedGrids N b.A b.pos
        ((div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power) a.sub.le μ Z ∧
      gridAt Y T μ = jumpTerminal Z T := by
  choose Z hz e using fun k => h k _ (start_nonneg k μ)
  refine ⟨Z,hz,?_⟩
  funext k ω i
  change Y k (start k μ) T ω i.val = Z k ω T i
  rw [e k]
  change zeroOutside (domain k) (Z k ω (T:ℝ).toNNReal) i.val = _
  rw [Real.toNNReal_coe]
  exact dite_eq_left i.property

def MarkedRows (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val)
    (a : Admissible δ.val γ) (U : State → Paths.Process Ω) (T : ℝ≥0) : Prop :=
  ∀ μ, ∃ (S : Strip) (ha : Convex ℝ b.A),
    (∀ k, CoversActive (jumpModel b a k) S T) ∧
    ∀ n, Nonempty (CappedMild N S μ T b.A b.ξ γ ha b.pos
      ((div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power) a.sub.le (U μ T) n)

theorem MarkedGrids.probes (h : MarkedGrids N b a Y) (ht : 0 < T)
    (rows : MarkedRows N b a U T) (μ : State) :
    Tests P (gridAt Y T μ) (U μ T) := by
  obtain ⟨Z,hz,eq⟩ := h.at_start μ T
  obtain ⟨S,_,hc,hm⟩ := rows μ
  rw [eq]
  intro j
  apply Theory12.DC30.stable_pair (D:=N) (S:=S) (μ:=μ.toMeasure) (NNReal.coe_pos.mpr ht)
  exact fun n => (hm n).map fun r => (r.lift hc hz).toRead (NNReal.coe_pos.mpr ht)

end Unified.Laplace30.DualOrder
