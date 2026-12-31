import Unified.Theory01.JumpTerminal
import Unified.Theory03.StageApproximation
import DriverSquare

open SHEClosed.Joint
open Filter MeasureTheory ProbabilityTheory Unified Unified.Stable SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory01.JumpTerminal
universe v
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {δ : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

/-- Nonzero existence is needed by the kernel square bound. -/
theorem existence (hg : 1/δ.val ≤ γ ∧ γ < 1) : jumpExistence.{v} δ γ := by
  intro ν hn
  obtain ⟨Ω,m,P,hP,F,c,r,D,X,u,h⟩ := stable_nonempty ν δ hn hg.1 hg.2
  obtain ⟨S,l,Q,hQ,G,gr,gc,E,Y,z,hs,_⟩ := liftStart.{v} (Shift.jump_start_iff.mp h).2
  exact ⟨S,l,Q,hQ,G,gr,gc,E,Y,z,Shift.jump_start_iff.mpr ⟨hn,hs⟩⟩

/-- Zero is allowed for the marginal and has the absorbing kernel even
at delay zero. Only a driver is needed for the empty-path argument. -/
theorem kernelZero (hg : 1/δ.val ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    Shift.jumpKernel.{v} (b:=δ) hg t 0 = Measure.dirac 0 := by
  obtain ⟨S,l,Q,hQ,G,hr,hc,e,hp,ha,hi⟩ :=
    Theory02.WhiteTerminal.lift_space.{v} (madeDriver δ).future
  exact jumpStateZero (Couple.liftPRM (madeDriver δ) hp ha hi) hg t

theorem zeroLimit (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) :
    Tendsto (fun n : ℕ => stableLaw (madeDriver δ) 0 hg.1 hg.2 ht (k:=n+2) (Nat.succ_pos _))
      atTop (𝓝 (⟨Measure.dirac 0,inferInstance⟩ : Marginal)) := by
  have eq : kernelLaw.{0} δ hg T 0 = (⟨Measure.dirac 0,inferInstance⟩ : Marginal) :=
    ProbabilityMeasure.toMeasure_injective (kernelZero.{0} hg T)
  rw [← eq]
  exact finiteLimit.{0} 0 hg ht

theorem output (hg : 1/δ.val ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    jumpOutput.{v} δ γ t (Shift.jumpKernel.{v} (b:=δ) hg t) :=
  jumpResolvedOutput hg (existence hg) t (kernelZero hg t)

/-- The stages and the actual observations use Type 0. The target is
the selected Markov kernel of the original driver's universe. -/
theorem approximation (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) :
    stageApproximation.{0} δ (fun _ => Limit.truncated δ) δ.val γ T
      (Shift.jumpKernel.{v} (b:=δ) hg T) :=
  Theory03.Terminal.stable_approximation δ hg.1 hg.2 ht (identify.{v} hg)

theorem halfApproximation (hg : 1/δ.val ≤ γ ∧ γ < 1) {h : ℝ} (hh : 0 < h) :
    stageApproximation.{0} δ (fun _ => Limit.truncated δ) δ.val γ (h/2).toNNReal
      (Shift.jumpKernel.{v} (b:=δ) hg (h/2).toNNReal) :=
  approximation hg (Real.toNNReal_pos.mpr (half_pos hh))

/-- Both stochastic inputs discharged. The original solution stays on
its own complete right-continuous filtration. -/
theorem splice {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {t : ℝ} (sol : LocalSolution D γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    spliceInput P F Φ X (scaling δ.val γ) t :=
  jumpSpliceOfStages sol mΦ dom (existence.{v} sol.admissible)
    (fun _ hh _ => halfApproximation.{v} sol.admissible hh)

end Unified.Theory01.JumpTerminal
