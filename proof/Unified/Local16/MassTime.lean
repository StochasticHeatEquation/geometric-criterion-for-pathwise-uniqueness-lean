import Unified.Local16.CenterClock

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

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

open scoped ContDiff

def supA (A : ℝ → ℝ) := sSup (Set.range fun x => |A x|)

theorem le_supA (c : Control a) (x : ℝ) : |c.A x| ≤ supA c.A :=
  le_csSup ⟨c.K, by rintro _ ⟨y,rfl⟩; exact c.bounded y⟩ ⟨x,rfl⟩

theorem supA_le (c : Control a) : supA c.A ≤ c.K :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact c.bounded x)

theorem supA_nonneg (c : Control a) : 0 ≤ supA c.A :=
  (abs_nonneg _).trans (c.le_supA 0)

def massTime (c : Control a) (s : ℝ) := Real.exp (c.phase s * supA c.A)
def massTimeDt (c : Control a) (s : ℝ) := -(supA c.A * c.massTime s) / c.δ
def massBack (c : Control a) (d : ℝ) (s x : ℝ) :=
  c.massTime s * MildKernel.φ (d/2) 0 s x
def massBackDt (c : Control a) (d : ℝ) (s x : ℝ) :=
  c.massTimeDt s * MildKernel.φ (d/2) 0 s x -
    1/2 * Mild.spaceDeriv (c.massBack d) s x

theorem massTime_deriv (c : Control a) (s : ℝ) : HasDerivAt c.massTime (c.massTimeDt s) s := by
  have hp : HasDerivAt c.phase (-(1/c.δ)) s :=
    ((hasDerivAt_id' s).div_const c.δ).const_sub 1
  convert (hp.mul_const (supA c.A)).exp using 1
  · rfl
  unfold massTimeDt massTime
  ring

theorem massTime_bounds (c : Control a) {s : ℝ} (hs : s ∈ Icc 0 c.δ) :
    0 ≤ c.massTime s ∧ c.massTime s ≤ Real.exp c.K :=
  ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
    ((mul_le_of_le_one_left c.supA_nonneg (c.phase_mem hs).2).trans c.supA_le)⟩

theorem massBack_dx (c : Control a) (d s x : ℝ) :
    deriv (c.massBack d s) x = c.massTime s * deriv (MildKernel.φ (d/2) 0 s) x :=
  (((MildKernel.smooth (d/2) 0 s).differentiable (by simp) x).hasDerivAt.const_mul _).deriv

theorem massBack_lap (c : Control a) (d s x : ℝ) :
    Mild.spaceDeriv (c.massBack d) s x =
      c.massTime s * deriv (deriv (MildKernel.φ (d/2) 0 s)) x := by
  have h := ((MildKernel.smooth (d/2) 0 s).of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  rw [Mild.spaceDeriv,show deriv (c.massBack d s) = _ from funext (c.massBack_dx d s)]
  exact (((h.differentiable (by simp)) x).hasDerivAt.const_mul _).deriv

theorem massBack_time (c : Control a) {s : ℝ} (hs : s < d/2) (x : ℝ) :
    HasDerivAt (fun t => c.massBack d t x) (c.massBackDt d s x) s := by
  rw [massBackDt,massBack_lap]
  convert (c.massTime_deriv s).mul (MildKernel.time_deriv hs 0 x) using 1
  · rfl
  ring

theorem massBack_probe (c : Control a) (d : ℝ) : Probe c d 1 0 (c.massBack d) := by
  refine ⟨zero_le_one,le_rfl,fun s hs _ x => ?_⟩
  have hw := c.massTime_bounds hs
  have hn : 0 ≤ Weighted.w d (s,x) := heatKernel_nonneg _ _
  have he : MildKernel.φ (d/2) 0 s x = Weighted.w d (s,x) := by
    simp [MildKernel.φ,Weighted.w,heatKernel_neg]
  rw [massBack,he,abs_of_nonneg (mul_nonneg hw.1 hn),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  simp only [jetCost,mul_zero,mul_one,zero_add,add_zero]
  linarith [hw.2,Real.exp_pos c.K]

end Unified.Local16.Control
