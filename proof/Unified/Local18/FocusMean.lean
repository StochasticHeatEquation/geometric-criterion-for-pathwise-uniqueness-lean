import Unified.Local18.FocusRead

/-! Full and strict exterior heat readings of a focused actual solution.
The D > 0 and arbitrary k forms cover all D ≥ 128 and both drivers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Local18.Reuse17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction

open Unified.Local18.Focus
namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

variable {T : ℝ≥0} {r : ℝ} {A : Set ℝ}


variable {b D : ℝ}

theorem focus_full (h : HeatLaw P μ X) (hb : b ∈ Ioo (0:ℝ) 1) (hD : 0 < D)
    (k : ℝ) :
    Integrable (fun ω => ∫ y, heatKernel D y
      ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) P ∧
    (∫ ω, (∫ y, heatKernel D y ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) ∂P) =
      b^(-k) * ∫ x, (∫ z, heatKernel (1-b) (z-x) * heatKernel (D*b) z) ∂(μ : Measure ℝ) := by
  simpa only [preimage_univ,setIntegral_univ] using focus_window h hb hD k MeasurableSet.univ

theorem focus_tail (h : HeatLaw P μ X) (hb : b ∈ Ioo (0:ℝ) 1) (hD : 0 < D)
    (k R : ℝ) :
    Integrable (fun ω => ∫ y in {y : ℝ | R < |y|}, heatKernel D y
      ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) P ∧
    (∫ ω, (∫ y in {y : ℝ | R < |y|}, heatKernel D y
      ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) ∂P) =
      b^(-k) * ∫ x, (∫ z in {z : ℝ | R * Real.sqrt b < |z|},
        heatKernel (1-b) (z-x) * heatKernel (D*b) z) ∂(μ : Measure ℝ) := by
  have pre : (fun z : ℝ => z / Real.sqrt b) ⁻¹' {y : ℝ | R < |y|} =
      {z : ℝ | R * Real.sqrt b < |z|} := by
    ext z
    have hs := Real.sqrt_pos.mpr hb.1
    simp only [mem_preimage,mem_ofPred_eq,abs_div,abs_of_pos hs,lt_div_iff₀ hs]
  have m : MeasurableSet {y : ℝ | R < |y|} := measurableSet_lt measurable_const continuous_abs.measurable
  simpa only [pre] using focus_window h hb hD k m

theorem focus_drift (h : HeatLaw P μ X) (hb : b ∈ Ioo (0:ℝ) 1) (hD : 0 < D)
    (k : ℝ) :
    (∫ ω, (∫ y, heatKernel D y ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) ∂P) =
      b^(-k) * ∫ x, heatKernel (1+(D-1)*b) x ∂(μ : Measure ℝ) := by
  rw [(focus_full h hb hD k).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have e := integral_heatKernel_mul_heatKernel (mul_pos hD hb.1) (sub_pos.mpr hb.2) 0 x
  simp only [zero_sub,heatKernel_neg,show D*b+(1-b)=1+(D-1)*b by ring] at e
  simpa only [mul_comm (heatKernel (D*b) _)] using e

def FocusMeans (P : Measure Ω) (μ : FM) (X : Paths.Process Ω) : Prop :=
  ∀ b D k : ℝ, b ∈ Ioo (0:ℝ) 1 → 128 ≤ D →
    let Z := fun ω => (focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)
    (∫ ω, (∫ y, heatKernel D y ∂Z ω) ∂P) =
      b^(-k) * ∫ x, heatKernel (1+(D-1)*b) x ∂(μ : Measure ℝ) ∧
    ∀ R : ℝ, (∫ ω, (∫ y in {y : ℝ | R < |y|}, heatKernel D y ∂Z ω) ∂P) =
      ∫ x, b^(-k) * (∫ z in {z : ℝ | R * Real.sqrt b < |z|},
        heatKernel (1-b) (z-x) * heatKernel (D*b) z) ∂(μ : Measure ℝ)

theorem focus_means (h : HeatLaw P μ X) : FocusMeans P μ X := by
  intro b D k hb hD
  have hp : 0 < D := by linarith
  refine ⟨focus_drift h hb hp k,fun R => ?_⟩
  rw [integral_const_mul]
  exact (focus_tail h hb hp k R).2

variable [IsProbabilityMeasure P]
variable [F.IsRightContinuous] [F.IsComplete P] {γ : ℝ}
    {W : WhiteNoise P F} {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem white_focus_means (h : WhiteStart W γ (fun _ => μ) X u) : FocusMeans P μ X :=
  focus_means (white_start_heat_law h)

theorem jump_focus_means (h : JumpStart N γ (fun _ => μ) X u) : FocusMeans P μ X :=
  focus_means (jump_start_heat_law h)

end Unified.Local18
