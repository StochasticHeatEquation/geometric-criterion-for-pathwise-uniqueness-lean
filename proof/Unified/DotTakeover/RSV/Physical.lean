import Unified.DotTakeover.RSV.Main
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

variable {α z ρ : ℝ} {u v : ℝ → ℝ}

/-- The physical representative need only agree on nonnegative marks. -/
theorem physical_mark (hα : 1 < α) (h₂ : α ≤ 2) (z : ℝ) (hr : 0 < ρ)
    (h : EqOn v (physical z ρ u) (Ici 0)) (hu : Domain α u) :
    Domain α v ∧ A α v = z * ρ^α * A α u := by
  have hd := (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp hu.1
  have h0 := hd.1 0 self_mem_Ici
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc : ContDiffOn ℝ 2 (fun w => ρ*w) (Ici 0) := by fun_prop
    have cp : ContDiffOn ℝ 2 (physical z ρ u) (Ici 0) :=
      contDiffOn_const.mul (hu.1.comp hc (fun _ hw => mul_nonneg hr.le hw))
    exact cp.congr h
  · intro hlt
    let f := fun x : ℝ => compError u x * x^(-1-α)
    have hi : IntegrableOn (fun w => f (ρ*w)) (Ioi (0:ℝ)) := by
      rw [integrableOn_Ioi_comp_mul_left_iff f 0 hr, mul_zero]
      exact hu.2 hlt
    refine (hi.integrable.const_mul (z / ρ^(-1-α))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have he : compError v w = z * compError u (ρ*w) := by
      rw [← physical_error z hr h0 w]
      unfold compError
      rw [h (Ioi_subset_Ici_self hw), h self_mem_Ici, rightD_congr h self_mem_Ici]
    change (z / ρ^(-1-α)) * (compError u (ρ*w) * (ρ*w)^(-1-α)) =
      compError v w * w^(-1-α)
    rw [he, Real.mul_rpow hr.le (le_of_lt hw)]
    field_simp [(Real.rpow_pos_of_pos hr (-1-α)).ne']
  · rcases lt_or_eq_of_le h₂ with ht | rfl
    · let s : Stable.Index := ⟨α,hα,ht⟩
      change A s.val v = z * ρ^s.val * A s.val u
      rw [A_stable s, A_stable s, levy_congr s h, levy_physical s z hr h0]
    · rw [A_gaussian, A_gaussian, rightD_congr (rightD_congr h) self_mem_Ici,
        physical_second z hr hd.1 (hd.2.2.differentiableOn one_ne_zero 0 self_mem_Ici),
        Real.rpow_two]

/-- π is the physical rate measure, e.g. ϱ(y)^j dy. The normalized law
continues to come from the state m and the original heat coordinate L. -/
def relativeRate (α z : ℝ) (a L : ℝ → ℝ) (π : Measure ℝ) :=
  (π.withDensity (fun y => ENNReal.ofReal ((a y / z)^α))).map L

theorem relativeRate_finite (α z : ℝ) (a L : ℝ → ℝ) (π : Measure ℝ)
    (hi : Integrable (fun y => (a y / z)^α) π) :
    IsFiniteMeasure (relativeRate α z a L π) := by
  let : IsFiniteMeasure (π.withDensity fun y => ENNReal.ofReal ((a y/z)^α)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  exact Measure.isFiniteMeasure_map _ _

/-- Any of the four computed rows transfers back to the same physical
insertion. The scalar z is kept outside the relative operator. -/
theorem physical_row {F : Test} {a L : ℝ → ℝ} {m π : Measure ℝ} {c : ℝ}
    (hα : 1 < α) (h₂ : α ≤ 2) (ha : ∀ y, 0 < a y) (ham : Measurable a)
    (hL : Measurable L) (hz : 0 < ∫ y, a y ∂m)
    (row : Computes α (relativeRate α (∫ y, a y ∂m) a L π) F
      (∫ y, a y ∂m) (normalized a L m) c) :
    (∀ y, Domain α (inserted F a L m y)) ∧
    Integrable (fun y => A α (inserted F a L m y)) π ∧
    (∫ y, A α (inserted F a L m y) ∂π) = (∫ y, a y ∂m) * c := by
  let z := ∫ y, a y ∂m
  let w := fun y => ENNReal.ofReal ((a y/z)^α)
  let f := fun t => A α (relative F z (normalized a L m) t)
  have hw : Measurable w := by unfold w; fun_prop
  have htop : ∀ᵐ y ∂π, w y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm (y : ℝ) := physical_mark hα h₂ z (div_pos (ha y) hz)
    (inserted_eq F (fun r => (ha r).le) hL hz y) (row.domain (L y))
  have he : (fun y => A α (inserted F a L m y)) =
      fun y => z * ((w y).toReal • f (L y)) := by
    funext y
    rw [(hm y).2, smul_eq_mul, mul_assoc]
    change z * ((a y/z)^α * f (L y)) = _
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos (ha y) hz).le _)]
  have hf : Integrable f ((π.withDensity w).map L) := row.outer
  have hi := (integrable_map_measure hf.aestronglyMeasurable hL.aemeasurable).mp hf
  have hj := (integrable_withDensity_iff_integrable_smul' hw htop).mp hi
  refine ⟨fun y => (hm y).1, ?_, ?_⟩
  · rw [he]
    exact hj.const_mul z
  · change (∫ y, (fun x => A α (inserted F a L m x)) y ∂π) = z * c
    rw [he, integral_const_mul, ← row.value]
    change _ = z * (∫ t, f t ∂(π.withDensity w).map L)
    rw [integral_map hL.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw htop]

end Unified.DotTakeover.RSV
