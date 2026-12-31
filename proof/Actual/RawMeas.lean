import Actual.PathMeas
import Actual.ProjectionLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit
open SheTheorem Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {v : Paths.Field Ω} {α : Index} {k : ℕ}

theorem coordinates_meas {g : ℕ → Node → Ω → ℝ} (hg : ∀ n c, 2 ≤ c.1 → Measurable (g n c)) :
    Measurable (coordinates g) := by
  apply Measurable.of_eval
  intro i
  unfold coordinates
  cases Encodable.decode (α:=ℕ × Node) i with
  | none => exact measurable_const
  | some z =>
    rcases z with ⟨n,c⟩
    by_cases h : 2 ≤ c.1
    · simp only [h,ite_true]
      exact hg _ _ h
    simp only [h,ite_false]
    exact measurable_const

theorem white_meas (W : WhiteNoise P F) : Measurable (white W) :=
  coordinates_meas fun _ _ _ => measurable_const.mul (W.measurable _)

variable [F.IsComplete P]

theorem raw_meas (D : MarkedPRM α P F) (L : Layer α k) : Measurable (raw D L) := by
  apply coordinates_meas
  intro n c hc
  change Measurable (trace (fun ω => select L (D.N ω)) (select L (intensity α)) n c)
  rw [← cell_value D L hc (le_refl (stop n c))]
  exact (D.value_adapted (cell_window L hc n) _).mono (F.le _) le_rfl

theorem stable_meas [F.IsRightContinuous] (D : MarkedPRM α P F) : Measurable (stable D) := by
  unfold stable
  apply coordinates_meas
  intro n c hc
  simp only [dite_eq_left hc]
  have hi := (stable_rect D n c hc).choose_spec
  obtain ⟨I,hI,ha,_⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
  exact meas_ae (P:=P) (F:=F) ((ha (stop n c)).mono (F.le _) le_rfl)
    ((hi.unique hI).mono fun _ h => h (stop n c))

theorem pairAt_meas (D : MarkedPRM α P F) (L : Layer α k)
    {a γ : ℝ} (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) :
    Measurable (pairAt D L μ b hk hg) :=
  (path_meas (P:=P) (Driven.stage_pred D L μ b hk hg) (stage_rep D L μ b hk hg)).prodMk (raw_meas D L)

theorem white_pair_meas (W : WhiteNoise P F)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    Measurable fun ω => (path v ω,white W ω) :=
  (path_meas (P:=P) hv (limit_rep hv hl)).prodMk (white_meas W)

theorem stable_pair_meas [F.IsRightContinuous] (D : MarkedPRM α P F)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    Measurable fun ω => (path v ω,stable D ω) :=
  (path_meas (P:=P) hv (limit_rep hv hl)).prodMk (stable_meas D)

end SHEClosed.Actual.PathSpace
