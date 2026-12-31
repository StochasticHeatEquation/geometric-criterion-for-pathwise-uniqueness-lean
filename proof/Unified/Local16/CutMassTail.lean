import Unified.Local16.CutMassTailReal

/-! Actual original cut-mass-tail, with one constant chosen before
starts, regularization, sample space, cut and tail target. The ordinary
cut-mass-moment theorem is used at the actual common driver. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable SHEUnified.Group11
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

def CutMassTailBound {Ω : Type*} [m : MeasurableSpace Ω] (Q : Measure Ω)
    (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω) (q B C : ℝ) : Prop :=
  ∀ r : ℝ≥0, r ≤ 2 → ∀ K : ℝ, B < K → ∀ᵐ w ∂Q, w ∈ massCap X Y r B →
    Q[(massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ)) | F r] w ≤ 2*C*K^(1-q) ∧
    condLExp (F r) Q ((massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ≥0∞))) w ≤
      ENNReal.ofReal (2*C*K^(1-q))

end Unified.Local16
