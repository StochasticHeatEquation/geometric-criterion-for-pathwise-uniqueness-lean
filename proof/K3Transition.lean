import K3Physical
import Actual.FullSolution
import Unified.Local16.RegBoundsActual

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem CriticalGeometry
open Unified Unified.Local16
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u v

structure Run (a γ b : ℝ) (μ : State) (c : Scheme a) where
  Ω : Type u
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [complete : F.IsComplete P]
  [right : F.IsRightContinuous]
  D : ClockRoot.Driver P F a
  X : Paths.Process Ω
  ufield : Paths.Field Ω
  sol : SchemePath D c γ μ X ufield

attribute [local instance] Run.m Run.prob Run.complete Run.right
variable {a γ b : ℝ} {μ : State}
theorem Run.meas {c : Scheme a} (w : Run a γ b μ c) : Measurable (w.X (1-b).toNNReal) := by
  obtain @⟨Ω,m,P,prob,F,complete,right,D,X,u,h⟩ := w
  cases D with
  | white W => exact h.data.adapted.measurable
  | marked N => exact h.data.adapted.measurable

def Run.law {c : Scheme a} (w : Run a γ b μ c) : ProbabilityMeasure State :=
  ⟨w.P.map (w.X (1-b).toNNReal),⟨by rw [Measure.map_apply w.meas MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

structure RegularRun (a γ b : ℝ) where
  start : State
  ξ : ℝ
  pos : 0 < ξ
  A : Set ℝ
  interval : OrdConnected A
  bounded : a < 2 → Bornology.IsBounded A
  full : a = 2 → A = univ
  run : Run.{u} a γ b start (.regularized ξ pos A interval bounded full)

abbrev RegularRun.law (w : RegularRun a γ b) := w.run.law

def Full {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (D : ClockRoot.Driver P F a) (γ : ℝ) (μ : State)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  match D with
  | .white W => Gaussian.Solution W γ μ X u
  | .marked N => Stable.Solution N γ μ X u

open SHEClosed.Actual.Regularity SHEClosed.Actual.Tight.Series in
theorem power_solution {L : ℝ} (hl : 0 < L) (hx : μ ∈ box (2*L))
    (w : Run a γ b μ .power) : Full w.D γ μ w.X w.ufield := by
  have hn : μ ≠ 0 := by
    intro e
    have h := hx.1
    rw [e] at h
    have hpos : 0 < (2*L)⁻¹ := by positivity
    exact hpos.not_ge (by simpa [heatMoment] using h)
  obtain @⟨Ω,m,P,prob,F,complete,right,D,X,u,h⟩ := w
  cases D with
  | white W => exact (gaussian_iff hn).mpr (white_power_path (W:=W) h)
  | marked N => exact ((stable_iff (D:=N) hn).mpr (marked_power_path (D:=N) h)).toSolution

#print axioms power_solution
theorem compact_entry_actual {L M ε r k : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hl : 0 < L)
    (power : State → ProbabilityMeasure State)
    (identify : ∀ x ∈ box (2*L), ∀ z : Run.{v} a γ b x .power,
      Full z.D γ x z.X z.ufield → z.law = power x)
    (lower : ∀ x ∈ box (2*L), ENNReal.ofReal (8 * b ^ r) ≤
      (power x : Measure State) {ν | zoomState ν b k 0 ∈ target L ε})
    (limit : ∀ w : ℕ → RegularRun.{u} a γ b, (∀ n, (w n).start ∈ starts L M) →
      Tendsto (fun n => (w n).ξ) atTop (𝓝 0) →
      (∀ l d : ℝ, ∀ᶠ n in atTop, Icc l d ⊆ (w n).A) →
      ∀ x ∈ starts L M, Tendsto (fun n => (w n).start) atTop (𝓝 x) →
      ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (z : Run.{v} a γ b x .power),
        Tendsto (fun n => (w (ψ n)).law) atTop (𝓝 z.law)) :
    ∃ ξ > (0:ℝ), ∃ R > (0:ℝ), ∀ w : RegularRun.{u} a γ b, w.ξ ≤ ξ →
      Icc (-R) R ⊆ w.A → w.start ∈ starts L M →
      ENNReal.ofReal (6 * b ^ r) ≤
        w.run.P {ω | zoomState (w.run.X (1-b).toNNReal ω) b k 0 ∈ target L ε} := by
  have lim : ∀ w : ℕ → RegularRun.{u} a γ b, (∀ n, (w n).start ∈ starts L M) →
      (∀ n, 0 < (w n).ξ) → Tendsto (fun n => (w n).ξ) atTop (𝓝 0) →
      (∀ l d : ℝ, ∀ᶠ n in atTop, Icc l d ⊆ (w n).A) →
      ∀ x ∈ starts L M, Tendsto (fun n => (w n).start) atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => (w (ψ n)).law) atTop (𝓝 (power x)) := by
    intro w hw _ hξ hA x hx tx
    obtain ⟨ψ,hψ,z,hz⟩ := limit w hw hξ hA x hx tx
    exact ⟨ψ,hψ,identify x hx.1 z (power_solution hl hx.1 z) ▸ hz⟩
  obtain ⟨ξ,hξ,R,hR,H⟩ := compact_entry RegularRun.start RegularRun.law power
    RegularRun.ξ RegularRun.A hb.1 hm k L ε r lim lower
  refine ⟨ξ,hξ,R,hR,fun w hw ha hx => ?_⟩
  have le := H w ⟨w.pos,hw⟩ ha hx
  change _ ≤ (w.run.P.map (w.run.X (1-b).toNNReal)) _ at le
  rw [Measure.map_apply w.run.meas (event_open hb.1 k L ε).measurableSet] at le
  exact le

#print axioms Run.meas
#print axioms compact_entry_actual
end SHEUnified.K3.Physical