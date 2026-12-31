import Unified.Local16.ExpFinal

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {m₀ : ℝ}
open scoped ContDiff


def window (c : Control a) (s : ℝ) := c.phase s * Real.exp (c.phase s * c.K)
def windowDt (c : Control a) (s : ℝ) :=
  -(Real.exp (c.phase s * c.K) + c.K * c.window s) / c.δ
def backward (c : Control a) (d : ℝ) (s x : ℝ) :=
  c.window s * MildKernel.φ (d/2) 0 s x
def backwardDt (c : Control a) (d : ℝ) (s x : ℝ) :=
  c.windowDt s * MildKernel.φ (d/2) 0 s x -
    1/2 * Mild.spaceDeriv (c.backward d) s x

theorem window_deriv (c : Control a) (s : ℝ) : HasDerivAt c.window (c.windowDt s) s := by
  have hp : HasDerivAt c.phase (-(1/c.δ)) s :=
    ((hasDerivAt_id' s).div_const c.δ).const_sub 1
  convert hp.mul (hp.mul_const c.K).exp using 1
  · rfl
  unfold windowDt window
  ring

theorem window_bounds (c : Control a) {s : ℝ} (hs : s ∈ Icc 0 c.δ) :
    0 ≤ c.window s ∧ c.window s ≤ Real.exp c.K ∧ 1 ≤ Real.exp (c.phase s*c.K) := by
  have hk := (abs_nonneg _).trans (c.bounded 0)
  have hp := c.phase_mem hs
  exact ⟨mul_nonneg hp.1 (Real.exp_pos _).le,
    (mul_le_of_le_one_left (Real.exp_pos _).le hp.2).trans
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left hk hp.2)),
    Real.one_le_exp_iff.mpr (mul_nonneg hp.1 hk)⟩

theorem backward_dx (c : Control a) (d s x : ℝ) :
    deriv (c.backward d s) x = c.window s * deriv (MildKernel.φ (d/2) 0 s) x :=
  (((MildKernel.smooth (d/2) 0 s).differentiable (by simp) x).hasDerivAt.const_mul _).deriv

theorem backward_lap (c : Control a) (d s x : ℝ) :
    Mild.spaceDeriv (c.backward d) s x =
      c.window s * deriv (deriv (MildKernel.φ (d/2) 0 s)) x := by
  have h := ((MildKernel.smooth (d/2) 0 s).of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  rw [Mild.spaceDeriv,show deriv (c.backward d s) = _ from funext (c.backward_dx d s)]
  exact (((h.differentiable (by simp)) x).hasDerivAt.const_mul _).deriv

theorem backward_time (c : Control a) {s : ℝ} (hs : s < d/2) (x : ℝ) :
    HasDerivAt (fun t => c.backward d t x) (c.backwardDt d s x) s := by
  rw [backwardDt,backward_lap]
  convert (c.window_deriv s).mul (MildKernel.time_deriv hs 0 x) using 1
  · rfl
  ring

theorem backward_probe (c : Control a) (d : ℝ) : Probe c d 1 0 (c.backward d) := by
  refine ⟨zero_le_one,le_rfl,fun s hs _ x => ?_⟩
  have hw := c.window_bounds hs
  have hn : 0 ≤ Weighted.w d (s,x) := heatKernel_nonneg _ _
  have he : MildKernel.φ (d/2) 0 s x = Weighted.w d (s,x) := by
    simp [MildKernel.φ,Weighted.w,heatKernel_neg]
  rw [backward,he,abs_of_nonneg (mul_nonneg hw.1 hn),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  simp only [jetCost,mul_zero,mul_one,zero_add,add_zero]
  linarith [hw.2,Real.exp_pos c.K]

end Unified.Local16.Control
