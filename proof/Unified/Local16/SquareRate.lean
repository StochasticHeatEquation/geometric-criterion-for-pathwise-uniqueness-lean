import Unified.Local16.JumpTilt
import Mathlib.MeasureTheory.Integral.Prod

/-!
Deterministic square rate in space and marks. All bounds refer to the
original intensity in setting.tex (25b7dffd). They are uniform even over
arbitrary measurable nonnegative spatial profiles. A fixed compact support
bound for A can be used as S, with its finite Lebesgue measure.
-/

open MeasureTheory Set Unified.Stable
open scoped ENNReal

noncomputable section
namespace Unified.Local16

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ}

/-- Integrate a section-wise bound, proving product integrability as well. -/
theorem product_bound (hf : Measurable f) (hp : ∀ p, 0 ≤ f p)
    (hi : ∀ x, Integrable (fun y => f (x,y)) ν)
    {b : X → ℝ} (hb : Integrable b μ) (h : ∀ x, (∫ y, f (x,y) ∂ν) ≤ b x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) ≤ ∫ x, b x ∂μ := by
  have hm : AEStronglyMeasurable f (μ.prod ν) := hf.aestronglyMeasurable
  have hj : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
    refine hb.mono' hm.integral_prod_right' (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hp (x,y))]
    exact h x
  have hk : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ hi, ?_⟩
    simpa only [Real.norm_of_nonneg (hp _)] using hj
  refine ⟨hk, ?_⟩
  rw [integral_prod _ hk]
  exact integral_mono hj hb h

theorem product_bound_on (hf : Measurable f) (hp : ∀ p, 0 ≤ f p)
    (hi : ∀ x, Integrable (fun y => f (x,y)) ν)
    {S : Set X} (hS : MeasurableSet S) (hs : μ S ≠ ∞)
    {B : ℝ} (h : ∀ x, (∫ y, f (x,y) ∂ν) ≤ S.indicator (fun _ => B) x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) ≤ μ.real S * B := by
  have hb : Integrable (S.indicator (fun _ => B)) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hs)
  simpa only [integral_indicator hS, setIntegral_const, smul_eq_mul] using
    product_bound hf hp hi hb h

end Product

variable (a : Index) {δ N γ K l : ℝ}

theorem measurable_tilt {X : Type*} [MeasurableSpace X] (δ N γ l : ℝ)
    {A u z : X → ℝ} (hA : Measurable A) (hu : Measurable u) (hz : Measurable z) :
    Measurable (fun x => tilt a δ N γ l (A x) (u x) (z x)) := by
  have hm : Measurable (fun x => amplitude δ N γ (A x) (u x)) :=
    Measurable.ite (measurableSet_le hu measurable_const)
      ((hA.mul (hu.pow_const (1 - γ))).div_const δ) measurable_const
  exact Measurable.ite (hz measurableSet_Ioc)
    ((hz.mul hm).div_const (smallMoment a l)) measurable_const

def rateCap (a : Index) (δ N γ K l : ℝ) (S : Set ℝ) : ℝ :=
  volume.real S * (bound δ N γ K ^ 2 / smallMoment a l)

/-- Bound for the actual space-mark integral per unit time. -/
theorem square_rate (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : γ < 1) (hl : 0 < l)
    {S : Set ℝ} (hS : MeasurableSet S) (hs : volume S ≠ ∞)
    {A u : ℝ → ℝ} (mA : Measurable A) (mu : Measurable u)
    (supp : Function.support A ⊆ S) (hA : ∀ y, |A y| ≤ K) (hu : ∀ y, 0 ≤ u y) :
    Integrable (fun p : ℝ × ℝ => tilt a δ N γ l (A p.1) (u p.1) p.2 ^ 2)
      (volume.prod (marks a)) ∧
    (∫ p : ℝ × ℝ, tilt a δ N γ l (A p.1) (u p.1) p.2 ^ 2 ∂volume.prod (marks a)) ≤
      rateCap a δ N γ K l S := by
  unfold rateCap
  refine product_bound_on (μ := volume) (ν := marks a)
    (f := fun p : ℝ × ℝ => tilt a δ N γ l (A p.1) (u p.1) p.2 ^ 2)
    (B := bound δ N γ K ^ 2 / smallMoment a l)
    ((measurable_tilt a δ N γ l (mA.comp measurable_fst) (mu.comp measurable_fst)
      measurable_snd).pow_const (2 : ℕ)) (fun _ => sq_nonneg _)
    (fun y => (square_mark a hl δ N γ (A y) (u y)).1) hS hs ?_
  intro y
  dsimp only
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact square_mark_le a hδ hN hγ hl (hA y) (hu y)
  · have hz : A y = 0 := by
      by_contra hn
      exact hy (supp hn)
    rw [indicator_of_notMem hy, (square_mark a hl δ N γ (A y) (u y)).2]
    simp [amplitude, hz]

/-- Fubini gives the exact rate before the uniform spatial estimate. -/
theorem square_rate_eq (hl : 0 < l) (δ N γ : ℝ) (A u : ℝ → ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => tilt a δ N γ l (A p.1) (u p.1) p.2 ^ 2)
      (volume.prod (marks a))) :
    (∫ p : ℝ × ℝ, tilt a δ N γ l (A p.1) (u p.1) p.2 ^ 2 ∂volume.prod (marks a)) =
      ∫ y, amplitude δ N γ (A y) (u y) ^ 2 / smallMoment a l := by
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun y => (square_mark a hl δ N γ (A y) (u y)).2)

end Unified.Local16
