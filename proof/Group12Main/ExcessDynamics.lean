import Group12Main.ExcessPrice
import Group12Main.ExcessWalsh
import Group12Main.ExcessPoisson

/- The unit-interval test is a theorem from the unpriced excess weak
   equation. No moment bound, auxiliary tilt, stopped formula or
   survival probability is required of the two drivers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {μ δ ν : FM} {u v : Paths.Field Ω}
    {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}

theorem field_clock (h : Evolution p P F (fun _ => μ) X
    (fun t ω y => u t ω y + v t ω y)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ z, Clock.power (excessField p.j u v) p.j ω z ∂Clock.spaceTime T) < ∞ := by
  filter_upwards [h.clock] with ω hw T
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hw T)
  simp only [Clock.power, field_intensity (zero_lt_one.trans_le p.hj),ENNReal.coe_add]
  exact tsub_le_self

def WhiteExcess (W : WhiteNoise P F) (γ : ℝ) (δ : FM) (Z : Paths.Process Ω)
    (u v : Paths.Field Ω) : Prop :=
  ∃ hp : Paths.PredictableField F.predictable (excessField (2*γ) u v),
    ∀ f, ∀ hf : Gaussian.IsTest f,
      Gaussian.WeakIdentity W γ δ Z (excessField (2*γ) u v) hp f hf

def JumpExcess {e : Stable.Index} (D : Stable.MarkedPRM e P F) (γ : ℝ)
    (δ : FM) (Z : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  ∀ f, Gaussian.IsTest f →
    Stable.LocalIdentity D γ δ Z (excessField (e.val*γ) u v) f

theorem white_data {W N : WhiteNoise P F} (nz : μ ≠ 0)
    (upper : Gaussian.WeakSolution W γ μ X (fun t ω y => u t ω y + v t ω y))
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PathData P F 2 δ Z v)
    (h : WhiteExcess N γ δ Z u v) :
    ExcessTilt.Data (Resolve.white γ upper.admissible) P F (fun _ => δ) Z
      (excessField (2*γ) u v) := by
  have up := white_evolution (white_start_iff.mp ((gaussian_iff nz).mpr upper)).2
  obtain ⟨hp,he⟩ := h
  have root : Gaussian.RootInput N γ δ Z (excessField (2*γ) u v) :=
    ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans upper.admissible.1,hp,
      fun T => (field_clock up).mono fun _ hw => hw T,he⟩
  exact excess_data up hu hv (ExcessTilt.root_white_tilt root hv.cadlag hv.initial)

set_option maxHeartbeats 1400000 in
theorem jump_data {e : Stable.Index} {W N : Stable.MarkedPRM e P F} (nz : μ ≠ 0)
    (upper : Stable.LocalWeakSolution W γ μ X (fun t ω y => u t ω y + v t ω y))
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PathData P F e.val δ Z v)
    (h : JumpExcess N γ δ Z u v) :
    ExcessTilt.Data (Resolve.jump e γ upper.admissible) P F (fun _ => δ) Z
      (excessField (e.val*γ) u v) := by
  have up := jump_evolution (jump_start_iff.mp ((stable_iff nz).mpr upper)).2
  have q := field_clock (u := u) (v := v) up
  have root : Stable.RootInput N γ δ Z (excessField (e.val*γ) u v) :=
    ⟨(one_div_pos.mpr (zero_lt_one.trans e.property.1)).le.trans upper.admissible.1,
      field_pred hu hv.predictable (e.val*γ),q,h⟩
  exact excess_data (u := u) (v := v) up hu hv (ExcessTilt.root_jump_tilt root hv.cadlag hv.initial)

def Equations (i : Option Stable.Index) (γ : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (μ δ : FM)
    (X Z : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  match i with
  | none => ∃ W N : WhiteNoise P F,
      Gaussian.WeakSolution W γ μ X (fun t ω y => u t ω y + v t ω y) ∧
      WhiteExcess N γ δ Z u v
  | some e => ∃ W N : Stable.MarkedPRM e P F,
      Stable.LocalWeakSolution W γ μ X (fun t ω y => u t ω y + v t ω y) ∧
      JumpExcess N γ δ Z u v

theorem tests_of_equations (nz : μ ≠ 0)
    (h : Equations i γ P F μ δ X Z u v)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PathData P F (orderedAlpha i) δ Z v)
    (a b R : ℝ) {C : ℝ} (hc : 0 < C) :
    clockTests P Z u v a b R (orderedAlpha i - orderedAlpha i*γ) (orderedAlpha i*γ) C := by
  cases i with
  | none =>
    obtain ⟨_,_,he,hz⟩ := h
    exact tests_of_tilt (white_data nz he hu hv hz) a b R hc
  | some e =>
    obtain ⟨_,_,he,hz⟩ := h
    exact tests_of_tilt (jump_data nz he hu hv hz) a b R hc

end SHEUnified.Group12.Increment
end
#check @SHEUnified.Group12.Increment.tests_of_equations
#print axioms SHEUnified.Group12.Increment.tests_of_equations
