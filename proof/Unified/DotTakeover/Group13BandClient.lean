import Unified.DotTakeover.Group13Band
import Unified.DotTakeover.Group13Clock
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Final application on the original filtration. Group13Clock is the
previously delivered module. Only its Group13.fromHits is used here. -/
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail
open scoped NNReal ENNReal

noncomputable section
namespace Group13.Band.Restricted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {S : Set Point} {R : Restricted a S P F}
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0}
    {M : ℝ≥0 → Ω → E}

/-- The paper uses the uncentred norm of the integral started at r. -/
def hit (r T : ℝ≥0) (M : ℝ≥0 → Ω → E) (l : ℝ) : Set Ω :=
  {x | ENNReal.ofReal l < ⨆ s ∈ Icc (r : ℝ) T, ‖M s.toNNReal x‖ₑ}

theorem IsJump.conditional_tail [Countable ι] (j : R.IsJump b H r T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) {l : ℝ} (hl : 0 < l) :
    P⁻[(hit r T M l).indicator (fun _ => (1 : ℝ≥0∞)) | F r] ≤ᵐ[P] fun x =>
      finiteConstant a *
        P⁻[fun w => min 1 (clock a.val r T H w / ENNReal.ofReal (l^a.val)) | F r] x := by
  let U := {x | ENNReal.ofReal l < maximum r T M x}
  have hu : MeasurableSet U :=
    measurableSet_lt measurable_const (maximum_meas j.1 j.2.1 r T)
  have he : (hit r T M l).indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[P]
      U.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [j.zero h hf] with x hx
    have hu' : x ∈ hit r T M l ↔ x ∈ U := by
      change ENNReal.ofReal l < (⨆ s ∈ Icc (r : ℝ) T, ‖M s.toNNReal x‖ₑ) ↔
        ENNReal.ofReal l < maximum r T M x
      simp only [maximum, hx r le_rfl, sub_zero]
    by_cases hhit : x ∈ hit r T M l
    · rw [indicator_of_mem hhit, indicator_of_mem (hu'.mp hhit)]
    · rw [indicator_of_notMem hhit, indicator_of_notMem (mt hu'.mpr hhit)]
  have hm := condLExp_congr_ae (mΩ := F r) he
  have hc := Group13.fromHits (P := P) (F.le r) hu
    (Y := fun w => min 1 (clock a.val r T H w / ENNReal.ofReal (l^a.val)))
    (K := finiteConstant a) (fun _ hG => j.event_tail h hf hG hl)
  filter_upwards [hm, hc] with x hx hk
  exact hx.le.trans hk

/-- On the usual original space there exists a single integral version for
all thresholds. No basis, ambient PRM, or relationship between versions
on different spaces is required as input. -/
theorem stable_clock_tail [F.IsComplete P] [F.IsRightContinuous]
    (R : Restricted a S P F) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    finiteConstant a < ∞ ∧
      ∃ (s : Set E) (b : HilbertBasis s ℝ E) (M : ℝ≥0 → Ω → E),
        s.Countable ∧ R.IsJump b H r T M ∧
        ∀ l : ℝ, 0 < l →
          P⁻[(hit r T M l).indicator (fun _ => (1 : ℝ≥0∞)) | F r] ≤ᵐ[P] fun x =>
          finiteConstant a *
            P⁻[fun w => min 1 (clock a.val r T H w / ENNReal.ofReal (l^a.val)) | F r] x := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨M,j⟩ := R.jump_exists b h hf
  exact ⟨finiteConstant_lt_top a, s, b, M, hs, j, fun _ hl => j.conditional_tail h hf hl⟩

end Group13.Band.Restricted
#print axioms Group13.Band.Restricted.IsJump.conditional_tail
#print axioms Group13.Band.Restricted.stable_clock_tail
