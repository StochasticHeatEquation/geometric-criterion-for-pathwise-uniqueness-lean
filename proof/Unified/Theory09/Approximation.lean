import Unified.Theory09.Tensor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Polynomial Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Unified.Theory09

inductive SmoothSum : (ℝ → ℝ → ℝ) → Prop
  | pure (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
      (ku : HasCompactSupport u) (kv : HasCompactSupport v) :
      SmoothSum (fun x y => u x * v y)
  | add {F G} : SmoothSum F → SmoothSum G → SmoothSum (fun x y => F x y + G x y)

theorem SmoothSum.cont {F} (h : SmoothSum F) : Continuous (Function.uncurry F) := by
  induction h with
  | pure u v hu hv _ _ => exact (hu.continuous.comp continuous_fst).mul (hv.continuous.comp continuous_snd)
  | add _ _ ih ij => exact ih.add ij

private theorem poly_smooth (p : ℝ[X]) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

theorem cut_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (p : ℝ[X]) (ε : ℝ) : SmoothSum (cutKernel χ p ε) := by
  suffices ∀ F, Separated F → SmoothSum (fun x y => χ x * χ y * F x y / (1+ε)) from
    this _ (separated_diff p)
  intro F h
  induction h with
  | pure p q =>
    let u := fun x => χ x * (p.eval x * (1+ε)⁻¹)
    let v := fun y => χ y * q.eval y
    have hu : ContDiff ℝ ∞ u := hc.mul ((poly_smooth p).mul contDiff_const)
    have hv : ContDiff ℝ ∞ v := hc.mul (poly_smooth q)
    have ku : HasCompactSupport u :=
      hk.mul_right (f' := fun x => p.eval x * (1+ε)⁻¹)
    have kv : HasCompactSupport v := hk.mul_right (f' := fun y => q.eval y)
    convert SmoothSum.pure u v hu hv ku kv using 1
    funext x y
    unfold u v
    ring
  | add _ _ ih ij =>
    simp only [mul_add,add_div]
    exact .add ih ij

/-- One cutoff approximant with exact unit bound on the whole plane.
The polynomial before cutting and rescaling has simultaneous jet control. -/
theorem tensor_window {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (hb : ∀ x, |f x| ≤ 1)
    {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ (F : ℝ → ℝ → ℝ) (p : ℝ[X]), SmoothSum F ∧ (∀ x y, |F x y| ≤ 1) ∧
      (∀ x y, |x| ≤ R → |y| ≤ R → F x y = p.eval (x-y)/(1+ε)) ∧
      ∀ t ∈ Icc (-(4*R)) (4*R), |p.eval t - f t| ≤ ε ∧
        |p.derivative.eval t - g t| ≤ ε ∧ |p.derivative.derivative.eval t - h t| ≤ ε := by
  obtain ⟨p,hp⟩ := approx_two hf hg hh (R := 4*R) (by linarith) he
  let χ : ContDiffBump (0:ℝ) := ⟨R, 2*R, by linarith, by linarith⟩
  have hx (x : ℝ) (h : |x| ≤ R) : χ x = 1 :=
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact h)
  refine ⟨cutKernel χ p ε,p,cut_smooth χ.contDiff χ.hasCompactSupport p ε,
    cut_unit (R := 2*R) he (fun x => ?_) ?_ hb ?_, ?_,hp⟩
  · rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  · intro x h
    exact le_of_not_gt fun h' => h (χ.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; exact h'.le))
  · intro t ht
    rw [show 2*(2*R) = 4*R by ring] at ht
    exact (hp t ht).1
  · intro x y h₁ h₂
    simp [cutKernel,hx x h₁,hx y h₂]

theorem tensor_sequence {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (hb : ∀ x, |f x| ≤ 1) :
    ∃ F : ℕ → ℝ → ℝ → ℝ, (∀ n, SmoothSum (F n)) ∧
      (∀ n x y, |F n x y| ≤ 1) ∧ ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (f (x-y))) := by
  let R := fun n : ℕ => (n:ℝ)+1
  let ε := fun n : ℕ => 1/R n
  have hR (n) : 1 ≤ R n := by unfold R; simp
  have he (n) : 0 < ε n := by unfold ε R; positivity
  choose F p hs hu hw hp using fun n => tensor_window hf hg hh hb (hR n) (he n)
  refine ⟨F,hs,hu,fun x y => ?_⟩
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbig : ∀ᶠ n in atTop, |x| ≤ R n ∧ |y| ≤ R n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max |x| |y|))]
      with n hn
    unfold R
    exact ⟨by linarith [le_max_left |x| |y|],by linarith [le_max_right |x| |y|]⟩
  have ht : Tendsto (fun n => (p n).eval (x-y)) atTop (𝓝 (f (x-y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ hε
    filter_upwards [hbig] with n hn
    rw [Real.norm_eq_abs]
    exact (hp n _ (abs_le.mp ((abs_sub x y).trans (by linarith [hn.1,hn.2,hR n])))).1
  have ht' := ht.div ((tendsto_const_nhds (x := (1:ℝ))).add hε) (by norm_num)
  rw [add_zero,div_one] at ht'
  exact ht'.congr' (hbig.mono fun n hn => (hw n x y hn.1 hn.2).symm)

theorem pairing_limit {μ : Measure ℝ} [SFinite μ] {w : ℝ → ℝ}
    (hw : Integrable w μ) {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hs : ∀ n, SmoothSum (F n)) (hb : ∀ n x y, |F n x y| ≤ 1)
    (ht : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (G x y))) :
    Tendsto (fun n => (∫ p : ℝ × ℝ, w p.1 * w p.2 * F n p.1 p.2 ∂μ.prod μ) /
        (∫ y, w y ∂μ)^2) atTop
      (𝓝 ((∫ p : ℝ × ℝ, w p.1 * w p.2 * G p.1 p.2 ∂μ.prod μ) / (∫ y, w y ∂μ)^2)) := by
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (hw.mul_prod hw).aestronglyMeasurable.mul (hs n).cont.aestronglyMeasurable)
    (hw.mul_prod hw).norm ?_ ?_
  · intro n
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).le.trans (hb n _ _))
  · filter_upwards with p
    exact tendsto_const_nhds.mul (ht _ _)

#print axioms tensor_window
#print axioms tensor_sequence
#print axioms pairing_limit
end Unified.Theory09
