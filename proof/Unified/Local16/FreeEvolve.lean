import Unified.Local16.FreeNorm

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}
variable {U : ℝ → Ω → ℝ≥0} {a c D E : ℝ}

structure Bright (f : ℝ → ℝ) : Prop where
  test : IsTest f
  nonneg : 0 ≤ f
  nonzero : f ≠ 0

theorem Bright.pos (h : Bright f) : 0 < ∫ x, f x := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h.nonzero
  exact integral_pos_of_integrable_nonneg_ne_zero h.test.1.continuous
    (h.test.1.continuous.integrable_of_hasCompactSupport h.test.2) h.nonneg hx

theorem free_bounds (hf : Bright f) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ μ : FiniteMeasure ℝ, ∀ M : ℝ,
      c*M ≤ pair μ g → pair μ (heatKernel 64) ≤ D*M →
      a*M ≤ freeMean μ t f ∧ ∀ x ∈ tsupport f, HeatStart.evolve μ t x ≤ b*M := by
  obtain ⟨l,r,hl,hr,h⟩ := free_compare hf.test hg
  refine ⟨(∫ x, f x)*(l*c),r*D,mul_pos hf.pos (mul_pos hl hc),mul_pos hr hD,?_⟩
  intro t ht μ M hμ hm
  have hp : 0 < t := by linarith [ht.1]
  have hi : Integrable (heatKernel 64) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable μ (by norm_num : (0:ℝ)<64) 0
  constructor
  · obtain ⟨B,hB⟩ := hf.test.2.exists_bound_of_continuous hf.test.1.continuous
    have hfi : Integrable f := hf.test.1.continuous.integrable_of_hasCompactSupport hf.test.2
    have hgi : Integrable g μ.toMeasure := hg.1.continuous.integrable_of_hasCompactSupport hg.2
    rw [mul_assoc,← integral_mul_const]
    apply integral_mono (hfi.mul_const _) (free_product μ hp hf.test.1.continuous.measurable hB)
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    have hs : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hx)
    apply mul_le_mul_of_nonneg_left _ (hf.nonneg x)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hμ hl.le).trans ?_
    rw [pair,← integral_const_mul]
    exact integral_mono (hgi.const_mul _) (HeatStart.slice_integrable μ hp x) (fun y => (h t ht x hs y).1)
  · intro x hx
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hr.le)
    rw [pair,← integral_const_mul]
    exact integral_mono (HeatStart.slice_integrable μ hp x) (hi.const_mul _) (fun y => (h t ht x hx y).2)

theorem free_growth (ht : t ∈ Icc (1/2:ℝ) 1) (hk : 0 ≤ k) (hγ : 0 ≤ γ ∧ γ < 1)
    (hb : 0 < b) (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ b*M) (C : ℝ) :
    C * (t^k + t^(k*(1-γ))*x^γ) ≤ |C| * (1+b^γ) * (1+M^γ) := by
  have hp : 0 ≤ t := by linarith [ht.1]
  have ha := Real.rpow_le_one hp ht.2 hk
  have hd := Real.rpow_le_one hp ht.2 (mul_nonneg hk (sub_nonneg.mpr hγ.2.le))
  have he := Real.rpow_le_rpow hx hu hγ.1
  rw [Real.mul_rpow hb.le hM.le] at he
  rw [mul_assoc]
  apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
  have hn := (mul_le_of_le_one_left (Real.rpow_nonneg hx γ) hd).trans he
  nlinarith [Real.rpow_nonneg hb.le γ, Real.rpow_nonneg hM.le γ]

end Unified.Local16.Control
