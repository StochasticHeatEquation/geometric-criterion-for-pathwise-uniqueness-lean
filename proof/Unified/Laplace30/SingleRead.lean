import Unified.Laplace30.MarkedClosed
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

/-- A row is needed for only one start at one time. All other starts
and the actual target time may have different exceptional sets. -/
def SingleRead (D : Stable.MarkedPRM a P F) (b : Strong.Fixed a.val)
    (ok : RootAux.Admissible a.val γ) (T : ℝ≥0) (μ : State) (V : Ω → State) : Prop :=
  ∃ S : Strip, DualOrder.StripsFor b ok T S ∧
    ∀ k, Nonempty (CappedMild D S μ T b.A b.ξ γ b.interval.convex b.pos
      ((div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power)
      ok.sub.le V k)

theorem tests_one (z : DualOrder.MarkedGrids D b ok Y) (ht : 0 < T)
    (r : SingleRead D b ok T μ (Z T)) :
    Tests P (DualOrder.gridAt Y T μ) (Z T) := by
  obtain ⟨V,hv,eq⟩ := z.at_start μ T
  obtain ⟨S,hS,hm⟩ := r
  rw [eq]
  intro j
  apply stable_pair (D:=D) (S:=S) (μ:=μ.toMeasure) (NNReal.coe_pos.mpr ht)
  exact fun k => (hm k).map fun c => (c.lift hS.2.2 hv).toRead (NNReal.coe_pos.mpr ht)

/-- For a single initial measure use just its tests, without a
GridPass assumption involving the other starts. -/
theorem limit_one (z : DualOrder.MarkedGrids D b ok Y) (ht : 0 < T)
    (r : SingleRead D b ok T μ (Z T)) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun n => gridAverage P Y g T n μ) atTop
      (𝓝 (∫ ω, payoff g (Z T ω) ∂P)) := by
  have probes := tests_one (Z:=Z) z ht r
  have e := z.actual_evolution T
  let M : ℕ → Ω → Unit → State := fun k ω _ => DualOrder.terminal Y T μ k ω
  let N : Ω → Unit → State := fun ω _ => Z T ω
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨j,_,hj⟩ := Theory12.joint_weak_subseq (P:=P) (M:=M) (N:=N)
    (fun _ i => probes i) (s ∘ φ) hφ
  refine ⟨φ ∘ j,?_⟩
  have me (k : ℕ) : Measurable (fun ω => payoff g (DualOrder.terminal Y T μ k ω)) := by
    have m : Measurable (fun ω => DualOrder.vector k (Y k (DualOrder.start k μ) T ω)) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
        (e.meas k _ (DualOrder.start_nonneg k μ))
    exact ((payoff_cont g).comp (continuous_cell (Nat.succ_pos (k+1)))).measurable.comp m
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (fun n => (me (s (φ (j n)))).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun _ => ae_of_all _ fun _ => payoff_norm hg _
  · filter_upwards [hj] with ω hw
    exact ((payoff_cont g).tendsto _).comp (tendsto_pi_nhds.mp hw ())

end Unified.Laplace30.MarkedGrid
