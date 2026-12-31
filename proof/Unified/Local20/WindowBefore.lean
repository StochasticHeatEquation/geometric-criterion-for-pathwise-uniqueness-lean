import Unified.Local20.WindowL1
import Unified.Local20.WindowPower
import Unified.LipJump

/-! On the stochastic interval the original density agrees with the
initial heat plus the convolution emitted before the energy stop. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

def keep (T : ℝ≥0) (γ : ℝ) (ρ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : Conv.Space :=
  if (s : WithTop ℝ≥0) ≤ ρ ω then Conv.integrand T γ u s ω y else 0

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem keep_pred (hr : IsStoppingTime F ρ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (γ : ℝ) : Tail.Pred F (keep T γ ρ u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρ p.2} := by
    have ht : MeasurableSet {p : ℝ≥0 × Ω | p.1 = 0} :=
      Picard.predictable_time (F := F) (measurableSet_singleton 0)
    convert ht.union (predictable_stochasticInterval hr) using 1
    ext ⟨s,ω⟩
    simp only [mem_union,mem_ofPred_eq]
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h|h
    · subst s
      simp
    · simp [h,h.ne']
  exact Measurable.ite (measurable_fst hm) (Conv.integrand_pred hu T γ) measurable_const

theorem keep_fin (px : Shift.JumpEvolution D γ ξ X u) (T : ℝ≥0) (ρ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a.val 0 T (keep T γ ρ u) ω ≠ ∞ := by
  filter_upwards [px.conv_clock T] with ω hw
  refine ne_top_of_le_ne_top hw (Tail.clock_mono (zero_lt_one.trans a.property.1).le ?_ _ _ _)
  intro s w y
  unfold keep
  split <;> simp

theorem zero_jump (D : Stable.MarkedPRM a P F) (T : ℝ≥0) :
    Tail.Jump Conv.basis D 0 0 T univ 0 := by
  refine ⟨fun _ => measurable_const,fun _ => continuous_const.isCadlag,fun i => ?_⟩
  have hz : Stable.markedSlice (fun ω s y => Tail.component Conv.basis
      (0 : ℝ≥0 → Ω → ℝ → Conv.Space) i s ω y) 0 T univ = 0 := by
    ext z
    simp [Stable.markedSlice,Tail.component,indicator]
  rw [hz]
  simpa only [Pi.zero_apply,inner_zero_right] using! (Stable.Compensated.zero D)

theorem keep_before (px : Shift.JumpEvolution D γ ξ X u) (hr : IsStoppingTime F ρ)
    (j : Tail.Jump Conv.basis D (Conv.integrand T γ u) 0 T univ M)
    (k : Tail.Jump Conv.basis D (keep T γ ρ u) 0 T univ L) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ ρ ω →
      (M T ω) p = (L T ω) p := by
  have hz : ∀ᵐ ω ∂P, Tail.clock a.val 0 T (0 : ℝ≥0 → Ω → ℝ → Conv.Space) ω ≠ ∞ := by
    filter_upwards with ω
    simp [Tail.clock,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]
  have h := before_support (T := T) (τ := ρ) (M := M) (N := 0) (L := L)
    (P := P) (fun t _ b hb => Couple.jump_before (t := t) hr
      (Conv.integrand_pred px.paths.predictable T γ) (show Tail.Pred F (0 :
        ℝ≥0 → Ω → ℝ → Conv.Space) from measurable_const)
      (keep_pred hr px.paths.predictable T γ) (px.conv_clock T) hz (keep_fin px T ρ)
      j (zero_jump D T) k b (by
        intro s ω y
        unfold keep
        split <;> simp)
      (fun s ω y hs => by simp [Conv.integrand,real_inner_smul_right,hb s y hs]))
  filter_upwards [h] with ω hw
  have hs : Clock.spaceTime T ≤ volume := by rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
  filter_upwards [hw,ae_mono hs (Lp.coeFn_zero ℝ 2 volume)] with p hp he hh
  simpa only [Pi.zero_apply,he,sub_zero] using hp hh

end Unified.Local20.Window
#print axioms Unified.Local20.Window.keep_before
