import Unified.Theory09.SlotParts
import Unified.Theory09.Cutoff
import Unified.DotTakeover.NG.GaussianIto
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {f g : ℝ → ℝ} {A B : ℝ}

def Jet (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ y, |f y| ≤ A ∧ |deriv f y| ≤ A ∧ |deriv (deriv f) y| ≤ A

open scoped ContDiff in
def Test (f : ℝ → ℝ) := ContDiff ℝ ∞ f ∧ ∃ A, 0 ≤ A ∧ Jet f A

theorem Test.of_compact (hf : Gaussian.IsTest f) : Test f := by
  obtain ⟨a,ha⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨b,hb⟩ := hf.2.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hf.1).2.continuous
  obtain ⟨c,hc⟩ := (second_test hf).2.exists_bound_of_continuous (second_test hf).1.continuous
  refine ⟨hf.1,max a (max b c),((norm_nonneg _).trans (ha 0)).trans (le_max_left ..),
    fun x => ⟨(ha x).trans (le_max_left ..),(hb x).trans ((le_max_left ..).trans
    (le_max_right ..)),(hc x).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩

open scoped ContDiff in
theorem Test.heat {h : ℝ} (hh : 0 < h) (k x : ℝ) : Test (Theory09.weight h k x) := by
  have hw := MildKernel.smooth h x 0
  unfold MildKernel.φ at hw
  rw [sub_zero] at hw
  exact ⟨contDiff_const.mul hw,(weight_jet hh k x).2.2⟩

open scoped ContDiff in
theorem jet_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : Jet f A) (hb : Jet g B) :
    Jet (f*g) (4*(A*B)) := by
  have h₁ := hf.differentiable (by simp)
  have h₂ := hg.differentiable (by simp)
  have h₃ := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  have h₄ := (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
  intro x
  have hd : deriv (f*g) = deriv f * g + f * deriv g := funext fun y => deriv_mul (h₁ y) (h₂ y)
  have hd' := deriv_add ((h₃ x).mul (h₂ x)) ((h₁ x).mul (h₄ x))
  rw [hd,hd',deriv_mul (h₃ x) (h₂ x),deriv_mul (h₁ x) (h₄ x)]
  simp only [Pi.add_apply,Pi.mul_apply]
  have aux {a b : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a*b| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul h h' (abs_nonneg _) hA
  have hn := mul_nonneg hA hB
  obtain ⟨h₀,h₁,h₂⟩ := ha x
  obtain ⟨k₀,k₁,k₂⟩ := hb x
  refine ⟨(aux h₀ k₀).trans (by linarith),
    (abs_add_le ..).trans ((add_le_add (aux h₁ k₀) (aux h₀ k₁)).trans (by linarith)),?_⟩
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (aux h₂ k₀) (aux h₁ k₁)))
    ((abs_add_le ..).trans (add_le_add (aux h₁ k₁) (aux h₀ k₂)))).trans (by linarith))

theorem Test.mul (hf : Test f) (hg : Test g) : Test (f*g) := by
  obtain ⟨hf,A,hA,ha⟩ := hf
  obtain ⟨hg,B,hB,hb⟩ := hg
  exact ⟨hf.mul hg,_,by positivity,jet_mul hf hg hA hB ha hb⟩

def truncTest (f : ℝ → ℝ) (n : ℕ) := f * cut (n+1:ℝ)

theorem Test.cut (hf : Test f) (n : ℕ) : Gaussian.IsTest (truncTest f n) := by
  obtain ⟨hc,hk,_⟩ := cut_data (by simp : (1:ℝ) ≤ n+1)
  exact ⟨hf.1.mul hc,hk.mul_left⟩

theorem Test.bound (hf : Test f) :
    ∃ A, 0 ≤ A ∧ ∀ n, Jet (truncTest f n) A := by
  obtain ⟨K,hK,h⟩ := cut_uniform
  obtain ⟨hf,B,hB,hb⟩ := hf
  refine ⟨4*(B*K),by positivity,fun n => ?_⟩
  have hr : (1:ℝ) ≤ n+1 := by simp
  obtain ⟨h₀,h₁,h₂⟩ := h K le_rfl _ hr
  exact jet_mul hf (cut_data hr).1 hB (zero_le_one.trans hK) hb fun y =>
    ⟨h₀.bound y,h₁.bound y,h₂.bound y⟩

theorem local_trunc (f : ℝ → ℝ) (y : ℝ) :
    ∀ᶠ n in atTop, truncTest f n =ᶠ[𝓝 y] f := by
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hy : |y| < n+1 := (hN.trans_le (Nat.cast_le.mpr hn)).trans (lt_add_one _)
  filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with z hz
  simp only [truncTest,Pi.mul_apply,(cut_data (by simp : (1:ℝ) ≤ n+1)).2.2.inner z hz,mul_one]

theorem trunc_converges (f : ℝ → ℝ) (y : ℝ) :
    Tendsto (fun n => truncTest f n y) atTop (𝓝 (f y)) ∧
    Tendsto (fun n => deriv (deriv (truncTest f n)) y) atTop (𝓝 (deriv (deriv f) y)) := by
  exact ⟨tendsto_const_nhds.congr' ((local_trunc f y).mono fun _ h => h.eq_of_nhds.symm),
    tendsto_const_nhds.congr' ((local_trunc f y).mono fun _ h => h.deriv.deriv_eq.symm)⟩

theorem Test.integrals (hf : Test f) (μ : FiniteMeasure ℝ) :
    Tendsto (fun n => Gaussian.pair μ (truncTest f n)) atTop (𝓝 (Gaussian.pair μ f)) ∧
    Tendsto (fun n => Gaussian.pair μ (deriv (deriv (truncTest f n)))) atTop
      (𝓝 (Gaussian.pair μ (deriv (deriv f)))) := by
  obtain ⟨A,_,ha⟩ := hf.bound
  exact ⟨tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun n => (hf.cut n).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun y => (ha n y).1)
      (Eventually.of_forall fun y => (trunc_converges f y).1),
    tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun n => (second_test (hf.cut n)).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun y => (ha n y).2.2)
      (Eventually.of_forall fun y => (trunc_converges f y).2)⟩

end Unified.NG
