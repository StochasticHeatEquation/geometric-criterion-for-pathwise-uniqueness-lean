import L14Gap.QuarterGate
import Group12Main.Local
import ZoomBridge.AllGate
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open SHEUnified.Group12 SHEUnified.Group12.Increment SHEUnified.ZoomBridge
open SHEUnified.Group12.Drift (occ_meas translated_heat)
namespace SHEUnified.L14Gap
variable {i : Option Stable.Index} {γ L b : ℝ} {ν δ : FM}

local notation "mom" => Unified.Local17.Physical.moment

theorem upper_window (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν δ : FM, δ ≠ 0 → ∀ w : OrderedWeakPair.{0} i γ ν δ,
      originalWindow w 1 L ≤ B * mom (ν+δ) 4 := by
  let K := orderedKernel.{0} i hg
  have actual := ordered_actual.{0} hg
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  obtain ⟨D,S,pd,ps,z⟩ := Theory03.power_unit_survival actual
  obtain ⟨B,pb,bill⟩ := bill_cover (by linarith : 0 ≤ S) pd.le L
  refine ⟨B,pb,?_⟩
  intro ν δ nd w
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  let E : Set w.Ω := {ω | 0 < (w.Z 1 ω).toMeasure (Icc (-L) L)}
  change w.P.real E ≤ _
  obtain ⟨mX,law⟩ := ordered_weak_law hg (plus_nonzero nd ν) w.upper 1
  have sub : E ≤ᵐ[w.P] (w.X 1 ⁻¹' Drift.occupied L) := by
    filter_upwards [w.split] with ω h
    intro e
    change 0 < (w.X 1 ω).toMeasure (Icc (-L) L)
    rw [h 1]
    exact lt_of_lt_of_le e (show (w.Z 1 ω).toMeasure (Icc (-L) L) ≤
      (w.U 1 ω).toMeasure (Icc (-L) L) + (w.Z 1 ω).toMeasure (Icc (-L) L) from le_add_self)
  have le : w.P.real E ≤ w.P.real (w.X 1 ⁻¹' Drift.occupied L) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  rw [← map_measureReal_apply mX (occ_meas L),law] at le
  exact le.trans (bill _ _ (z (ν+δ)))

theorem small_lower (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν δ : FM, δ ≠ 0 →
      (1 ≤ mom δ 4 ∨ mom ν 4 ≤ mom δ 4 ^ (1/4:ℝ)) →
      ∀ w : OrderedWeakPair.{0} i γ ν δ,
        originalWindow w 1 L ≤ C * mom δ 4 ^ (1/4:ℝ) := by
  obtain ⟨B,pb,bill⟩ := upper_window hg L
  refine ⟨max 1 (2*B),zero_le_one.trans (le_max_left ..),?_⟩
  intro ν δ nd easy w
  letI := w.m
  letI := w.pr
  by_cases hl : 1 ≤ mom δ 4
  · have h := measureReal_mono (μ := w.P) (subset_univ
      {ω | 0 < (w.Z 1 ω).toMeasure (Icc (-L) L)})
    rw [probReal_univ] at h
    exact h.trans (one_le_mul_of_one_le_of_one_le (le_max_left ..)
      (Real.one_le_rpow hl (by norm_num)))
  have sm := easy.resolve_left hl
  have dh : mom δ 4 ≤ mom δ 4 ^ (1/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (moment_pos ⟨δ,nd⟩ (by norm_num : (0:ℝ)<4))
      (le_of_not_ge hl) (by norm_num : (1/4:ℝ) ≤ 1)
  have add : mom (ν+δ) 4 = mom ν 4 + mom δ 4 :=
    integral_add_measure (moment_int ν (by norm_num : (0:ℝ)<4))
      (moment_int δ (by norm_num : (0:ℝ)<4))
  refine (bill ν δ nd w).trans ?_
  rw [add]
  apply le_trans (b:= 2 * B * mom δ 4 ^ (1/4:ℝ))
  · nlinarith
  exact mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg (tail_nonneg δ 4) _)

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.upper_window
#print axioms SHEUnified.L14Gap.small_lower
