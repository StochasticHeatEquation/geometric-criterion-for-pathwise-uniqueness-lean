import Unified.ClockCutoff
import Unified.MildKernel
import Unified.HeatStart
import Unified.Gaussian

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {L M : ℝ} {μ : FiniteMeasure ℝ}

/-- The two moment inequalities of v8 zoom-access, at a positive level L. -/
def zoomBox (L : ℝ) : Set (FiniteMeasure ℝ) :=
  {μ | 1/L ≤ pair μ (heatKernel 1) ∧ pair μ (heatKernel 128) ≤ L}

theorem zoom_tail {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∀ x : ℝ, (R:ℝ) < |x| → heatKernel 1 x ≤ ε * heatKernel 128 x := by
  let a := (Real.sqrt (2 * Real.pi * 1))⁻¹
  let b := ε * (Real.sqrt (2 * Real.pi * 128))⁻¹
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (4 * (a/b))
  refine ⟨R,fun x hx => ?_⟩
  have h : a/b ≤ Real.exp (-(x^2)/(2*128) - -(x^2)/(2*1)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [hR.trans hx,sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]
  rw [heatKernel,heatKernel,ite_eq_left zero_lt_one,ite_eq_left (by norm_num : (0:ℝ) < 128),
    ← mul_assoc]
  rw [Real.exp_sub,div_le_div_iff₀ hb (Real.exp_pos _)] at h
  exact h.trans_eq (mul_comm _ _)

def seed (R : ℕ) (x : ℝ) := Clock.test R x * heatKernel 1 x

theorem seed_test (R : ℕ) : IsTest (seed R) := by
  have h : ContDiff ℝ ∞ (heatKernel 1) := by
    have he : heatKernel 1 = MildKernel.φ 1 0 0 := by
      funext x
      simp [MildKernel.φ,heatKernel_neg]
    rw [he]
    exact MildKernel.smooth 1 0 0
  exact ⟨(Clock.test_smooth R).1.mul h,(Clock.test_smooth R).2.mul_right⟩

theorem seed_nonneg (R : ℕ) (x : ℝ) : 0 ≤ seed R x :=
  mul_nonneg (Clock.test_nonneg R x) (heatKernel_nonneg _ _)

theorem zoom_seed (hL : 0 < L) :
    ∃ R : ℕ, ∀ μ ∈ zoomBox L, 1/(2*L) ≤ pair μ (seed R) := by
  let ε := 1/(2*L^2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR⟩ := zoom_tail he
  refine ⟨R,fun μ hμ => ?_⟩
  have hi (r : ℝ) (hr : 0 < r) : Integrable (heatKernel r) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable μ hr 0
  have hs : Integrable (seed R) μ.toMeasure :=
    (seed_test R).1.continuous.integrable_of_hasCompactSupport (seed_test R).2
  have hu : pair μ (heatKernel 1) ≤ pair μ (seed R) + ε * pair μ (heatKernel 128) := by
    unfold pair
    have ht := (hi 128 (by norm_num)).const_mul ε
    rw [← integral_const_mul,← integral_add hs ht]
    apply integral_mono (hi 1 zero_lt_one) (hs.add ht)
    intro x
    change heatKernel 1 x ≤ seed R x + ε * heatKernel 128 x
    rcases le_or_gt |x| R with hx|hx
    · rw [seed,Clock.test_core hx,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg he.le (heatKernel_nonneg _ _))
    · exact (hR x hx).trans (le_add_of_nonneg_left (seed_nonneg R x))
  have hε : ε * L = 1/(2*L) := by unfold ε; field_simp
  have h1 : 1/L = 2 * (1/(2*L)) := by field_simp
  linarith [hμ.1, mul_le_mul_of_nonneg_left hμ.2 he.le]

theorem zoom_seed_inf (hL : 0 < L) (hne : (zoomBox L).Nonempty) :
    ∃ R : ℕ, 0 < sInf ((fun μ => pair μ (seed R)) '' zoomBox L) ∧
      ∀ μ ∈ zoomBox L, 1/(2*L) ≤ pair μ (seed R) := by
  obtain ⟨R,hR⟩ := zoom_seed hL
  refine ⟨R,lt_of_lt_of_le (by positivity : 0 < 1/(2*L)) (le_csInf (hne.image _) ?_),hR⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact hR μ hμ

end Unified.Local16.Control
