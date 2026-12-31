import Unified.Local18.PositiveTestJump
import Unified.Local18.ZeroBoundary

/-! Pass from a countable set of positive lags and centres to every
heat probe by spatial and lag continuity for each of the two states.
This does not use a fixed-time version of a density at a jump. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Gaussian Unified.HeatStart
variable {b : Stable.Index} {D : Stable.MarkedPRM b P F} {γ : ℝ}


open TopologicalSpace

def HeatJumps (Y : Clock.Trajectory) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ r : ℝ, 0 < r → ∀ x : ℝ,
    evolve (Function.leftLim Y t) r x ≤ evolve (Y t) r x

theorem white_heat_jumps [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F} (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, HeatJumps (fun s => X s ω) := by
  filter_upwards [h.paths.gaussian rfl] with ω hw t ht r _ x
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [leftLim_eq_of_tendsto ((hw.tendsto t).mono_left nhdsWithin_le_nhds)]

theorem heat_both_continuous (η : FM) :
    Continuous (fun z : Ioi (0:ℝ) × ℝ => evolve η z.1.val z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (joint_continuous η z.1.property z.2).comp
    (f := fun p : Ioi (0:ℝ) × ℝ => (p.1.val,p.2)) (by fun_prop)

theorem jump_heat_jumps_of_equation (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (eq : TestLaw D γ μ X u) :
    ∀ᵐ ω ∂P, HeatJumps (fun s => X s ω) := by
  let A := Ioi (0:ℝ) × ℝ
  let d := denseSeq A
  filter_upwards [ae_all_iff.mpr (fun i => jump_heat_fixed_of_equation hc eq
    (d i).1.property (d i).2)] with ω hw t ht r hr x
  let η := Function.leftLim (fun s => X s ω) t
  exact (denseRange_denseSeq A).induction_on
    (p := fun z => evolve η z.1.val z.2 ≤ evolve (X t ω) z.1.val z.2)
    (⟨r,hr⟩,x) (isClosed_le (heat_both_continuous η) (heat_both_continuous (X t ω)))
    (fun i => hw i t ht)

theorem jump_heat_jumps [F.IsComplete P] (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, HeatJumps (fun s => X s ω) :=
  jump_heat_jumps_of_equation h.paths.cadlag (testLaw_of_local h.equation)

theorem z_left {Y : Clock.Trajectory} (hy : IsCadlag Y) {t : ℝ≥0} (ht : 0 < t)
    {r : ℝ} (hr : 0 < r) (k x : ℝ) :
    Function.leftLim (fun s => zRead (Y s) r k x) t =
      zRead (Function.leftLim Y t) r k x := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  exact leftLim_eq_of_tendsto ((((heat_state_cont hr x).tendsto _).comp
    (hy.tendsto_nhdsLT_leftLim t)).const_mul _)

theorem z_no_down {Y : Clock.Trajectory} (hy : IsCadlag Y) (hj : HeatJumps Y)
    {r : ℝ} (hr : 0 < r) (k x : ℝ) :
    IsCadlag (fun s => zRead (Y s) r k x) ∧ ∀ t : ℝ≥0, 0 < t →
      Function.leftLim (fun s => zRead (Y s) r k x) t ≤ zRead (Y t) r k x := by
  refine ⟨hy.continuous_comp (continuous_const.mul (heat_state_cont hr x)),fun t ht => ?_⟩
  rw [z_left hy ht hr]
  exact mul_le_mul_of_nonneg_left (hj t ht r hr x) (Real.rpow_nonneg hr.le _)

theorem anchor_no_down {Y : Clock.Trajectory} (hy : IsCadlag Y) (hj : HeatJumps Y)
    {a : ℝ} (ha : 0 < a) :
    IsCadlag (fun s => Cuts.anchor a (Y s)) ∧ ∀ t : ℝ≥0, 0 < t →
      Function.leftLim (fun s => Cuts.anchor a (Y s)) t ≤ Cuts.anchor a (Y t) := by
  have he (η : FM) : Cuts.anchor a η = zRead η (a/2) 0 0 := by
    simp only [Cuts.anchor,zRead,neg_zero,Real.rpow_zero,one_mul,evolve,zero_sub,heatKernel_neg]
  simp_rw [he]
  exact z_no_down hy hj (half_pos ha) 0 0

end Unified.Local18
