import Actual.ObservedFactor
import FiniteSplice

/- Fixed-time observations only. The exceptional set can depend on T.
   All inputs, including the marked PRM, are shared between the two maps. -/
open MeasureTheory Filter Set Unified Unified.Stable SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Slice
open CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory03.Terminal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {δ : Index} {a γ : ℝ} {k : ℕ} {T : ℝ≥0}

variable (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : SHEClosed.Conditional.Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)

theorem fixed_atom_zero (T : ℝ≥0) :
    ∀ᵐ ω ∂P, jumpMass (Driven.observed D L ω)
      (marked b γ k (Driven.stage D L μ b hk hg) ω) T = 0 :=
  (Law.absent D L T).mono fun _ hw => Law.no_jump_mass hw

variable [F.IsComplete P]

theorem fixed_density (hT : 0 < T) :
    ∀ᵐ ω ∂P, (observation D L μ b hk hg T ω).toMeasure =
      Paths.densityMeasure (Driven.stage D L μ b hk hg T ω) := by
  filter_upwards [finite_identity D L μ b hk hg, fixed_atom_zero D L μ b hk hg T]
    with ω h h0
  rw [(h T hT).1,h0,add_zero]

theorem fixed_observation (hT : 0 < T) :
    observation D L μ b hk hg T =ᵐ[P] stageState D L μ b hk hg T := by
  filter_upwards [fixed_density D L μ b hk hg hT, stageStateEq D L μ b hk hg hT]
    with ω ha hb
  exact FiniteMeasure.toMeasure_injective (ha.trans hb.symm)

theorem fixed_map (hT : 0 < T) :
    P.map (observation D L μ b hk hg T) = P.map (stageState D L μ b hk hg T) :=
  Measure.map_congr (fixed_observation D L μ b hk hg hT)

/-- A countable family of deterministic times may use a common event.
No assertion at arbitrary random jump times follows. -/
theorem countable_observation {ι : Type*} [Countable ι] (ts : ι → ℝ≥0)
    (ht : ∀ i, 0 < ts i) :
    ∀ᵐ ω ∂P, ∀ i, observation D L μ b hk hg (ts i) ω =
      stageState D L μ b hk hg (ts i) ω :=
  ae_all_iff.mpr fun i => fixed_observation D L μ b hk hg (ht i)

/-- The comparison also preserves any auxiliary observable on the same
space. This does not assert equality of the complete time paths. -/
theorem fixed_pair_map {E : Type*} [MeasurableSpace E] (Y : Ω → E) (hT : 0 < T) :
    P.map (fun ω => (Y ω,observation D L μ b hk hg T ω)) =
      P.map (fun ω => (Y ω,stageState D L μ b hk hg T ω)) := by
  apply Measure.map_congr
  filter_upwards [fixed_observation D L μ b hk hg hT] with ω h
  exact congrArg (Prod.mk (Y ω)) h

#check fixed_atom_zero
#print axioms fixed_atom_zero
#check fixed_density
#print axioms fixed_density
#check fixed_observation
#print axioms fixed_observation
#check fixed_map
#print axioms fixed_map
#check countable_observation
#print axioms countable_observation
#check fixed_pair_map
#print axioms fixed_pair_map
end Unified.Theory03.Terminal
