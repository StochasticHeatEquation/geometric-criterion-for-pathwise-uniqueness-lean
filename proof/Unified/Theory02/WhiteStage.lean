import Unified.Theory02.WhiteZero
import Unified.Theory03.StageApproximation

/- The stage observation and its law are the separate Theory03 input. -/
open Filter Set MeasureTheory Unified SheTheorem Unified.Stable
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace
open CriticalGeometry
open scoped NNReal Topology

noncomputable section
namespace Unified.Theory02.WhiteTerminal
universe v w
variable {γ : ℝ} {t : ℝ≥0}

/-- The actual auxiliary index, with the kernel on the original driver's universe. -/
theorem approximation (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) :
    stageApproximation.{0} auxiliaryIndex (fun _ => Limit.atomic auxiliaryIndex)
      2 γ t (Shift.whiteKernel.{v} hγ t) :=
  Theory03.Terminal.gaussian_approximation hγ.1 hγ.2 ht (identify_at.{v} hγ)

/-- The auxiliary PRM index can also be chosen independently of the exponent.
Its selected layer always has intensity 2 k² at mark 1/k. -/
theorem approximation_index (δ : Index) (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) :
    stageApproximation.{w} δ (fun _ => Limit.atomic δ) 2 γ t (Shift.whiteKernel.{v} hγ t) := by
  obtain ⟨S,l,Q,hQ,G,hr,hc,e,hp,ha,hi⟩ := lift_space.{w} (madeDriver δ).future
  let D : MarkedPRM δ Q G := pull_driver (madeDriver δ) hp (fun s => (ha s).comap_le)
    (fun s => by
      have h := hi s
      unfold futureCounts at h ⊢
      simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at h
      exact h)
  intro μ
  refine ⟨fun _ => S,fun _ => l,fun _ => Q,fun _ => hQ,fun _ => G,fun _ => hc,
    fun _ => D,fun n => n+2,fun _ => Nat.succ_pos _,
    white_range hγ.1 hγ.2,index_limit,?_⟩
  rw [Theory03.Terminal.gaussian_stage_laws (hg:=hγ.1) (hg':=hγ.2) (hT:=ht)]
  have e : kernelLaw hγ t μ = (⟨Shift.whiteKernel.{v} hγ t μ,inferInstance⟩ : Marginal) :=
    ProbabilityMeasure.toMeasure_injective (kernel_value.{v} hγ ht μ)
  rw [← e]
  exact Theory03.Terminal.state_limit
    (array_limit (fun _ => D) μ (j:=fun n => n+2)
      (fun _ => Nat.succ_pos _) index_limit hγ ht)

theorem half_approximation (δ : Index) (hγ : 1/2 ≤ γ ∧ γ < 1) {h : ℝ} (hh : 0 < h) :
    stageApproximation.{w} δ (fun _ => Limit.atomic δ) 2 γ (h/2).toNNReal
      (Shift.whiteKernel.{v} hγ (h/2).toNNReal) :=
  approximation_index δ hγ (Real.toNNReal_pos.mpr (half_pos hh))

end Unified.Theory02.WhiteTerminal
