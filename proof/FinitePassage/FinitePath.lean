import FinitePassage.Terminal
import Unified.DotTakeover.FiniteEvolution.FiniteEvolutionExact

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08 SHEUnified.K2.FilteredPlane
open SHEG14.V8 (Observed)
attribute [local instance] measure_borel measure_countable
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {δ : Index} {t : ℝ≥0}
    {X : ∀ n, Paths.Process (Ωn n)} {γ : ℝ} {k : ℕ → ℕ}

variable [∀ n, (Fn n).IsComplete (Pn n)]

theorem gaussian_finite_path_terminal (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    :
    (∀ n, Takeover.FiniteEvolutionData (γ:=γ) (B n) (atomic δ (hp n)) μ
      (.power (α:=2)) (hp n)
      (stage (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      (finitePath (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))) ∧
    TerminalLaws Pn
      (fun n => finitePath (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      t (GaussianAt γ μ t) := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  refine ⟨fun n => Takeover.stage_data (B n) (atomic δ (hp n)) μ .power (hp n) h,_,?_,gaussian_laws μ hp hk (fun _ => madeDriver δ) hg hg' ht⟩
  intro n
  dsimp only
  rw [at_positive (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg') ht]
  exact ⟨(observation_meas (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n)
    (white_range hg hg') h ht).aemeasurable,
    observation_law (B n) (madeDriver δ) (atomic δ (hp n)) μ .power (hp n) h ht⟩

theorem stable_finite_path_terminal (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    :
    (∀ n, Takeover.FiniteEvolutionData (γ:=γ) (B n) (truncated δ (hp n)) μ
      (.power (α:=δ.val)) (hp n)
      (stage (B n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))
      (finitePath (B n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))) ∧
    TerminalLaws Pn
      (fun n => finitePath (B n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))
      t (StableAt δ γ μ t) := by
  have h : Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,hg,hg'⟩
  refine ⟨fun n => Takeover.stage_data (B n) (truncated δ (hp n)) μ .power (hp n) h,_,?_,stable_laws μ hp hk (madeDriver δ) hg hg' ht⟩
  intro n
  dsimp only
  rw [at_positive (B n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg') ht]
  exact ⟨(observation_meas (B n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n)
    (stable_range δ hg hg') h ht).aemeasurable,
    observation_law (B n) (madeDriver δ) (truncated δ (hp n)) μ .power (hp n) h ht⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_finite_path_terminal
#print axioms SHEClosed.Actual.Passage.gaussian_finite_path_terminal
#check @SHEClosed.Actual.Passage.stable_finite_path_terminal
#print axioms SHEClosed.Actual.Passage.stable_finite_path_terminal
