import Unified.Laplace30.OrderSites
import Unified.Laplace30.MatchRead
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Mesh
open Unified.Laplace30.Lattice
local instance : BorelSpace State := Theory15.stateBorel
set_option maxHeartbeats 820000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {U : State → Paths.Process Ω} {Y : DualOrder.GridFamily Ω}

def realized (P : Measure Ω) (Y : DualOrder.GridFamily Ω) (T : ℝ≥0) (k : ℕ)
    (x : Profile) : Measure Profile := P.map (Y k x T)

theorem state_observations (h : DualOrder.GridPass P U T Y) (μ : State)
    (g : State →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, g (DualOrder.terminal Y T μ k ω) ∂P)
      atTop (𝓝 (∫ ω, g (U μ T ω) ∂P)) := by
  let M : ℕ → Ω → Unit → State := fun k ω _ => DualOrder.terminal Y T μ k ω
  let N : Ω → Unit → State := fun ω _ => U μ T ω
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨r,_,hr⟩ := Theory12.joint_weak_subseq (P:=P) (M:=M) (N:=N)
    (fun _ j => h.probes μ j) (s ∘ φ) hφ
  refine ⟨φ ∘ r,?_⟩
  have me (k : ℕ) : Measurable (fun ω => g (DualOrder.terminal Y T μ k ω)) :=
    (g.continuous.comp (Theory12.continuous_cell (Nat.succ_pos (k+1)))).measurable.comp
      (h.measurable μ k)
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖g‖)
    (fun n => (me (s (φ (r n)))).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _
  · filter_upwards [hr] with ω hw
    exact (g.continuous.tendsto _).comp (tendsto_pi_nhds.mp hw ())

theorem weak_from_probes (h : DualOrder.GridPass P U T Y)
    (m : ∀ μ, Measurable (U μ T))
    (e : ∀ k, ∀ x ∈ DualOrder.Lattice.cone (DualOrder.domain k), Measurable (Y k x T)) :
    WeakPass (DualOrder.laws P U T) (realized P Y T) := by
  refine ⟨fun k x hx => (Measure.isProbabilityMeasure_map_iff
    (e k x ((cone_match k x).mp hx)).aemeasurable).mpr inferInstance,?_,?_⟩
  · intro k x hx
    have hc := (cone_match k x).mp hx
    refine (ae_map_iff (e k x hc).aemeasurable ?_).mpr ?_
    · simp only [Set.ofPred_mem_eq]
      have eq : cone (sites k) = ⋂ i ∈ sites k, {z : Profile | 0 ≤ z i} := by
        ext z
        simp [cone]
      rw [eq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (measurable_pi_apply i)
    · filter_upwards [h.positive k x hc T ⟨T.coe_nonneg,le_rfl⟩] with ω hω
      exact (cone_match _ _).mpr hω
  · intro μ ip
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    change Tendsto (fun k => ∫ η, g η ∂(P.map (Y k (starts k μ) T)).map (rebuild k))
      atTop (𝓝 (∫ η, g η ∂P.map (U μ T)))
    rw [integral_map (m μ).aemeasurable g.continuous.aestronglyMeasurable]
    refine (state_observations h μ g).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [starts_match, integral_map (continuous_rebuild k).measurable.aemeasurable
      g.continuous.aestronglyMeasurable,
      integral_map (e k _ (DualOrder.start_nonneg k μ)).aemeasurable
      (show Continuous (fun x => g (rebuild k x)) from g.continuous.comp (continuous_rebuild k)).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [h.positive k _ (DualOrder.start_nonneg k μ) T ⟨T.coe_nonneg,le_rfl⟩]
      with ω hω
    exact congrArg g (rebuild_match hω).symm

end Unified.Laplace30.Mesh
