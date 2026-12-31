import Unified.Theory09.Jump
import Unified.Theory09.Approximation

open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory09

/-- A uniform derivative bound on the small-jump interval and linear
growth beyond it suffice, without a second derivative bound at infinity. -/
theorem scalar_control {B V W : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (V x) x)
    (hV : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt V (W x) x)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, |V x| ≤ M) (hw : ∀ x ∈ Icc (0:ℝ) 1, |W x| ≤ M)
    (hb : ∀ x : ℝ, 0 ≤ x → |B x| ≤ M*(1+x)) :
    |B 0| ≤ 4*M ∧ ∀ x : ℝ, 0 ≤ x →
      |B x - B 0| ≤ 4*M*x ∧ |B x - B 0 - x*V 0| ≤ 4*M*cost x := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb₀ := hb 0 le_rfl
  refine ⟨by linarith,fun x hx => ?_⟩
  by_cases hx' : x ≤ 1
  · have hxx : x ∈ Icc (0:ℝ) 1 := ⟨hx,hx'⟩
    have hi := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := B) (f' := V) (fun y hy => (hB y hy).hasDerivWithinAt)
      (fun y hy => (Real.norm_eq_abs _).le.trans (hv y hy)) h0 hxx
    rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx] at hi
    refine ⟨by nlinarith,?_⟩
    have hd (y : ℝ) (hy : y ∈ Icc (0:ℝ) x) : |V y - V 0| ≤ M*x := by
      have hj := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := V) (f' := W) (fun t ht => (hV t ht).hasDerivWithinAt)
        (fun t ht => (Real.norm_eq_abs _).le.trans (hw t ht)) h0
        (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1,hy.2.trans hx'⟩)
      rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hy.1] at hj
      exact hj.trans (mul_le_mul_of_nonneg_left hy.2 hm)
    have hr := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => B t - t*V 0) (f' := fun t => V t - V 0)
      (fun t ht => by
        have h := (hB t ⟨ht.1,ht.2.trans hx'⟩).sub ((hasDerivAt_id' t).mul_const (V 0))
        rw [one_mul] at h
        exact h.hasDerivWithinAt)
      (fun t ht => (Real.norm_eq_abs _).le.trans (hd t ht))
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
    simp only [Real.norm_eq_abs, zero_mul, sub_zero, abs_of_nonneg hx] at hr
    rw [cost,min_eq_left (by nlinarith : x^2 ≤ x),sub_right_comm]
    linarith [mul_nonneg hm (sq_nonneg x)]
  · have hi : |B x - B 0| ≤ 3*M*x :=
      (abs_sub _ _).trans (by nlinarith [hb x hx])
    refine ⟨by nlinarith, (abs_sub _ _).trans ?_⟩
    rw [cost,min_eq_right (by nlinarith : x ≤ x^2),abs_mul,abs_of_nonneg hx]
    nlinarith [hv 0 h0]

def meanPair (ν : Measure ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ p : ℝ × ℝ, F p.1 p.2 ∂ν.prod ν

def meanCross (ν : Measure ℝ) (F : ℝ → ℝ → ℝ) (y : ℝ) :=
  ∫ t, (F t y + F y t)/2 ∂ν

private theorem avg_bound {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (h : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂ν| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hl := integral_mono_of_nonneg (μ := ν) (f := fun x => ‖f x‖)
    (.of_forall fun _ => norm_nonneg _) (integrable_const (1:ℝ))
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (h x))
  simpa using hl

private theorem cross_bound {F : ℝ → ℝ → ℝ} (h : ∀ x y, |F x y| ≤ 1) (x y : ℝ) :
    |(F x y + F y x)/2| ≤ 1 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (F x y) (F y x), h x y, h y x]

/-- All three inputs to the rational jump update converge even at atoms.
No a.e. convergence under Lebesgue measure is substituted for pointwise convergence. -/
theorem mark_inputs (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ)
    {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hs : ∀ n, Continuous (Function.uncurry (F n))) (hb : ∀ n x z, |F n x z| ≤ 1)
    (ht : ∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (G x z))) :
    (∀ n, |meanPair ν (F n)| ≤ 1 ∧ |meanCross ν (F n) y| ≤ 1 ∧ |F n y y| ≤ 1) ∧
    Tendsto (fun n => meanPair ν (F n)) atTop (𝓝 (meanPair ν G)) ∧
    Tendsto (fun n => meanCross ν (F n) y) atTop (𝓝 (meanCross ν G y)) ∧
    Tendsto (fun n => F n y y) atTop (𝓝 (G y y)) := by
  refine ⟨fun n => ⟨avg_bound _ (fun p => hb n p.1 p.2),
    avg_bound _ (fun t => cross_bound (hb n) t y),hb n y y⟩,?_,?_,ht y y⟩
  · exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hs n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun p => (Real.norm_eq_abs _).le.trans (hb n p.1 p.2))
      (.of_forall fun p => ht p.1 p.2)
  · unfold meanCross
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
      (fun n => .of_forall fun t => (Real.norm_eq_abs _).le.trans (cross_bound (hb n) t y))
      (.of_forall fun t => ((ht t y).add (ht y t)).div_const _)
    intro n
    have h₁ : Continuous (fun t => F n t y) :=
      (hs n).comp (continuous_id.prodMk continuous_const)
    have h₂ : Continuous (fun t => F n y t) :=
      (hs n).comp (continuous_const.prodMk continuous_id)
    exact ((h₁.add h₂).div_const _).aestronglyMeasurable

#print axioms scalar_control
#print axioms mark_inputs
end Unified.Theory09

namespace Unified.Theory09

/-- The physical compensated integrand, assembled from the same test
kernel at the original state, a cross term, and the incoming atom. -/
def jumpTerm {Ω : Type*} (ν : Ω → Measure ℝ) (y U q : Ω → ℝ)
    (B V : Ω → ℝ → ℝ) (F : ℝ → ℝ → ℝ) (p : Ω × ℝ) : ℝ :=
  U p.1 * remainder (B p.1 0) (B p.1 (q p.1*p.2)) (V p.1 0)
    (meanPair (ν p.1) F) (meanCross (ν p.1) F (y p.1)) (F (y p.1) (y p.1)) (q p.1*p.2)

theorem tensor_jump_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (a : Stable.Index) (ν : Ω → Measure ℝ) (hν : ∀ᵐ w ∂μ, IsProbabilityMeasure (ν w))
    (y : Ω → ℝ) {U q : Ω → ℝ} {B V W : Ω → ℝ → ℝ} {M H : ℝ} (hm : 0 ≤ M)
    (hu : Integrable U μ) (hu₀ : ∀ᵐ w ∂μ, 0 ≤ U w) (hq : ∀ᵐ w ∂μ, q w ∈ Icc 0 H)
    (hr : ∀ᵐ w ∂μ, (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (B w) (V w x) x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (V w) (W w x) x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, |V w x| ≤ M) ∧ (∀ x ∈ Icc (0:ℝ) 1, |W w x| ≤ M) ∧
      (∀ x : ℝ, 0 ≤ x → |B w x| ≤ M*(1+x)))
    {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hs : ∀ n, Continuous (Function.uncurry (F n))) (hb : ∀ n x z, |F n x z| ≤ 1)
    (ht : ∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (G x z)))
    (hmeas : ∀ n, AEStronglyMeasurable (jumpTerm ν y U q B V (F n)) (μ.prod (Stable.marks a))) :
    Tendsto (fun n => ∫ p, jumpTerm ν y U q B V (F n) p ∂μ.prod (Stable.marks a)) atTop
      (𝓝 (∫ p, jumpTerm ν y U q B V G p ∂μ.prod (Stable.marks a))) := by
  refine stopped_jump_limit a (A := fun w => B w 0) (B := B) (L := fun w => V w 0)
    (C := fun n w => meanPair (ν w) (F n)) (c := fun w => meanPair (ν w) G)
    (D := fun n w => meanCross (ν w) (F n) (y w)) (d := fun w => meanCross (ν w) G (y w))
    (E := fun n w => F n (y w) (y w)) (e := fun w => G (y w) (y w))
    (M := 4*M) (by positivity) hu hu₀ hq ?_ ?_ ?_ hmeas
  · filter_upwards [hr] with w hw
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hw
    exact scalar_control hm h₁ h₂ h₃ h₄ h₅
  · intro n
    filter_upwards [hν] with w hw
    exact (mark_inputs (ν w) (y w) hs hb ht).1 n
  · filter_upwards [hν] with w hw
    exact (mark_inputs (ν w) (y w) hs hb ht).2

#print axioms tensor_jump_limit
end Unified.Theory09
