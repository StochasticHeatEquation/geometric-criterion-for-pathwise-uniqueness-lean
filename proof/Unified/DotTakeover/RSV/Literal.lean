import Unified.DotTakeover.RSV.Main

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

variable {p z : ℝ} {B : ℝ → ℝ}

theorem logBounds_iff (hb : ContDiffOn ℝ 2 B (Ioi 0)) :
    LogBounds B ↔ ∃ M : ℝ, ∀ y > 0, |B y| ≤ M ∧ |delta B y| ≤ M ∧
      |delta (delta B) y| ≤ M := by
  have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hb
  have hd := h.2.2.differentiableOn one_ne_zero
  have h2 (y : ℝ) (hy : 0 < y) := delta_twice (hd.differentiableAt (Ioi_mem_nhds hy))
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M,fun y hy => ?_⟩
    rw [h2 y hy]
    exact hM y hy
  · rintro ⟨M,hM⟩
    refine ⟨M,fun y hy => ?_⟩
    rw [← h2 y hy]
    exact hM y hy

theorem T₀_diff (hp : 0 < p) (hp1 : p ≤ 1) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    DifferentiableAt ℝ (T₀ p B) z ∧ DifferentiableAt ℝ (delta (T₀ p B)) z := by
  obtain ⟨h0,h1,_⟩ := log_jets hb hl
  rcases lt_or_eq_of_le hp1 with ht | rfl
  · rw [T₀, ite_eq_right ht.ne]
    refine ⟨(deriv_T hp ht le_rfl hz h0).differentiableAt, ?_⟩
    refine ((deriv_T hp ht le_rfl hz h1).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact delta_T hp ht le_rfl hy h0
  · rw [T₀_one]
    exact ⟨h0.diff z hz, h1.diff z hz⟩

theorem operator_product (α p : ℝ) (D : ℝ → ℝ) (z : ℝ)
    (hd : DifferentiableAt ℝ D z) (hd' : DifferentiableAt ℝ (delta D) z) :
    α*(p*D z - delta D z) - delta (fun x => p*D x - delta D x) z =
      α*p*D z - (α+p)*delta D z + delta (delta D) z := by
  have h : HasDerivAt (fun x => p*D x - delta D x)
      (p*deriv D z - deriv (delta D) z) z :=
    (hd.hasDerivAt.const_mul p).sub hd'.hasDerivAt
  change α*(p*D z - delta D z) - z*deriv (fun x => p*D x - delta D x) z =
    α*p*D z - (α+p)*delta D z + z*deriv (delta D) z
  rw [h.deriv, delta]
  ring

/-- Same statement with hypotheses unpacked and (α-δ)(p-δ) left unexpanded. -/
theorem relative_shape_variation_literal
    (α : ℝ) (hα : 1 < α) (h₂ : α ≤ 2) (z : ℝ) (hz : 0 < z)
    (n : Measure ℝ) [IsProbabilityMeasure n] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hg : Measurable g) (hg' : ∃ M : ℝ, ∀ t, ‖g t‖ ≤ M)
    (hK : Measurable (Function.uncurry K)) (hK' : ∃ M : ℝ, ∀ t s, ‖K t s‖ ≤ M)
    (hs : ∀ t s, K t s = K s t) (hu : ∀ t, K t t = 1)
    (B : ℝ → ℝ) (hb : ContDiffOn ℝ 2 B (Ioi 0))
    (hl : ∃ M : ℝ, ∀ y > 0, |B y| ≤ M ∧ |delta B y| ≤ M ∧ |delta (delta B) y| ≤ M) :
    let p := α-1
    let D := T₀ p B
    let r := μ.real univ
    let G := ∫ t, g t ∂n
    let f := fun t => ∫ s, K t s ∂n
    let C := ∫ t, f t ∂n
    let H := ∫ t, g t ∂μ
    let V := ∫ t, f t ∂μ
    N α μ (mass B) z n = r * (delta (delta D) z + delta D z) ∧
    N α μ (linearTest B g) z n =
      r*G*(delta (delta D) z - p*delta D z) + α*H*delta D z ∧
    N α μ (pairTest B K) z n =
      r*C*(α*(p*D z - delta D z) - delta (fun x => p*D x - delta D x) z)
        - 2*α*V*(p*D z - delta D z) + α*p*r*D z ∧
    N α μ (primitive B) z n = r * delta D z := by
  intro p D r G f C H V
  have hb' := (logBounds_iff hb).mpr hl
  have hp : 0 < p := sub_pos.mpr hα
  have hp1 : p ≤ 1 := by unfold p; linarith
  obtain ⟨hd,hd'⟩ := T₀_diff hp hp1 hz hb hb'
  rw [operator_product α p D z hd hd']
  exact relative_shape_variation α hα h₂ z hz n μ g K ⟨hg,hg',hK,hK',hs,hu⟩ B hb hb'

end Unified.DotTakeover.RSV
