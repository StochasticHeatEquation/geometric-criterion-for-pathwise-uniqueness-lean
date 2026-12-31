import Unified.Local18.WindowReuse
import Unified.HeatStart

/-! Bounds on the actual measure at each time strictly before the
common stop, and on its left state up to and including the stop. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Cuts
variable {Y : Clock.Trajectory} {T t : ℝ≥0} {j a : ℝ}


def zRead (η : FM) (h k x : ℝ) := h^(-k) * HeatStart.evolve η h x

theorem window_mass_bounds {b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R k : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ η : FM, ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
      zRead η h k x ∈ Icc (c * anchor a η) (B * (η.mass : ℝ)) := by
  obtain ⟨c,B,hc,hB,hw⟩ := weight_window ha hab R k
  refine ⟨c,B,hc,hB,fun η h hh x hx => ?_⟩
  have ht := ha.trans_le hh.1
  have hbw (y : ℝ) : ‖Cuts.weight h k x y‖ ≤ B := by
    rw [Real.norm_of_nonneg (weight_nonneg ht _ _ _)]
    exact (hw h hh x hx y).2
  have he : zRead η h k x = ∫ y, Cuts.weight h k x y ∂(η : Measure ℝ) := by
    rw [zRead,HeatStart.evolve,← integral_const_mul]
    rfl
  rw [he]
  refine ⟨?_,(le_abs_self _).trans (Clock.pairing_bound hbw _)⟩
  rw [anchor,← integral_const_mul]
  have hi : Integrable (heatKernel (a/2)) (η : Measure ℝ) := by
    apply Integrable.of_bound (continuous_heatKernel (half_pos ha)).aestronglyMeasurable
      (heatKernel (a/2) 0)
    filter_upwards with y
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero (half_pos ha) _
  exact integral_mono (hi.const_mul c)
    (Integrable.of_bound (weight_measurable ht k x).aestronglyMeasurable B (.of_forall hbw))
    (fun y => (hw h hh x hx y).1)

omit m in
theorem current_before {ω : Ω} {s : ℝ≥0} {n : ℕ}
    (hs : (s : WithTop ℝ≥0) < shapeStop X u a j n T t ω) :
    ((X s ω).mass : ℝ) ≤ n ∧ 1/(n:ℝ) ≤ anchor a (X s ω) := by
  simp only [shapeStop,lt_min_iff,WithTop.coe_lt_coe] at hs
  refine ⟨le_of_not_gt (fun h => hs.2.1.not_ge
    (csInf_le (OrderBot.bddBelow _) (Or.inr h))),?_⟩
  exact le_of_not_gt fun h => hs.2.2.1.not_ge (sInf_le ⟨s,rfl,h⟩)

omit m in
theorem left_before {ω : Ω} {s : ℝ≥0} {n : ℕ}
    (hy : IsCadlag (fun r => X r ω)) (ha : 0 < a) (hp : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ shapeStop X u a j n T t ω) :
    let η := Function.leftLim (fun r => X r ω) s
    (η.mass : ℝ) ≤ n ∧ 1/(n:ℝ) ≤ anchor a η := by
  simp only [shapeStop,le_min_iff,WithTop.coe_le_coe] at hs
  exact ⟨Clock.left_mass_le hy hp hs.2.1,anchor_left hy ha hp hs.2.2.1⟩

def PathWindow (X : Paths.Process Ω) (u : Paths.Field Ω) (j a b R k c B : ℝ)
    (n : ℕ) (T t : ℝ≥0) (ω : Ω) : Prop :=
  let ok := fun η : FM => ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
    zRead η h k x ∈ Icc (c * (1/(n:ℝ))) (B * n)
  (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < shapeStop X u a j n T t ω → ok (X s ω)) ∧
  (∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ shapeStop X u a j n T t ω →
    ok (Function.leftLim (fun r => X r ω) s))

omit m in
theorem path_window (X : Paths.Process Ω) (u : Paths.Field Ω) {b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (R k : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
      0 < c * (1/(n:ℝ)) ∧ 0 < B * n ∧ ∀ j : ℝ, ∀ T t : ℝ≥0, ∀ ω,
        IsCadlag (fun s => X s ω) → PathWindow X u j a b R k c B n T t ω := by
  obtain ⟨c,B,hc,hB,hw⟩ := window_mass_bounds ha hab R k
  refine ⟨c,B,hc,hB,fun n hn => ⟨by positivity,by positivity,?_⟩⟩
  intro j T t ω hy
  have bound (η : FM) (hm : (η.mass : ℝ) ≤ n ∧ 1/(n:ℝ) ≤ anchor a η)
      (h : ℝ) (hh : h ∈ Icc a b) (x : ℝ) (hx : |x| ≤ R) :
      zRead η h k x ∈ Icc (c * (1/(n:ℝ))) (B * n) :=
    ⟨(mul_le_mul_of_nonneg_left hm.2 hc.le).trans (hw η h hh x hx).1,
      (hw η h hh x hx).2.trans (mul_le_mul_of_nonneg_left hm.1 hB.le)⟩
  exact ⟨fun _ hs => bound _ (current_before hs),
    fun _ hp hs => bound _ (left_before hy ha hp hs)⟩

end Unified.Local18
