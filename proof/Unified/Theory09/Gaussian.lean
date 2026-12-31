import Unified.Theory09.Heat
import Unified.MildKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open Real Filter Topology Set SheTheorem
noncomputable section
namespace Unified.Theory09

private theorem decay_aux {t : ℝ} (ht : 0 < t) (y a : ℝ) :
    Tendsto (fun x => |y-x| ^ a * MildKernel.φ t y 0 x) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (show 0 < (2*t)⁻¹ by positivity) a).comp
    (Homeomorph.subLeft y).isClosedEmbedding.tendsto_cocompact
  have he := h.const_mul (√(2*π*t))⁻¹
  rw [mul_zero] at he
  refine he.congr' (.of_forall fun x => ?_)
  change (√(2*π*t))⁻¹ * (|y-x|^a * exp (-(2*t)⁻¹ * (y-x)^2)) = _
  simp only [MildKernel.φ,sub_zero,heatKernel,ite_eq_left ht,div_eq_mul_inv]
  ring_nf

theorem gaussian_decay {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let w := MildKernel.φ t y 0
    Tendsto w (cocompact ℝ) (𝓝 0) ∧
    Tendsto (deriv w) (cocompact ℝ) (𝓝 0) ∧
    Tendsto (deriv (deriv w)) (cocompact ℝ) (𝓝 0) := by
  have h₀ : Tendsto (MildKernel.φ t y 0) (cocompact ℝ) (𝓝 0) := by
    simpa using decay_aux ht y 0
  have h₁ := (decay_aux ht y 1).div_const t
  have h₂ := ((decay_aux ht y 2).div_const (t^2)).sub (h₀.const_mul t⁻¹)
  simp only [zero_div,mul_zero,sub_zero,rpow_two,sq_abs,rpow_one] at h₁ h₂
  refine ⟨h₀,?_,?_⟩
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    refine h₁.congr' (.of_forall fun x => ?_)
    have hp : 0 ≤ MildKernel.φ t y 0 x := heatKernel_nonneg _ _
    rw [Function.comp_apply,(MildKernel.dx ht y x).deriv,abs_mul,abs_div,abs_of_nonneg hp,sub_zero,abs_of_pos ht]
    ring
  · refine h₂.congr' (.of_forall fun x => ?_)
    rw [(MildKernel.dxx ht y x).deriv,sub_zero]
    ring

private theorem tail_bound {f : ℝ → ℝ} (hf : Tendsto f (cocompact ℝ) (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ R : ℝ in atTop, ∀ x, R ≤ |x| → |f x| ≤ δ := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hf
  have h : ∀ᶠ x in cocompact ℝ, |f x| < δ := hf.eventually (gt_mem_nhds hd)
  rw [cocompact_eq_atBot_atTop,← comap_abs_atTop,eventually_comap] at h
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  exact (eventually_ge_atTop R).mono fun _ hr x hx => (hR _ (hr.trans hx) x rfl).le

theorem gaussian_control {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∃ B : ℝ, ∀ K ≥ B, ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
    WeightControl (MildKernel.φ t y 0) K R δ ∧
    WeightControl (deriv (MildKernel.φ t y 0)) K R δ ∧
    WeightControl (deriv (deriv (MildKernel.φ t y 0))) K R δ := by
  obtain ⟨B,_,hb⟩ := MildKernel.bounds ht y
  obtain ⟨h₀,h₁,h₂⟩ := gaussian_decay ht y
  have h := hb 0 ⟨le_rfl,le_rfl⟩
  refine ⟨B,fun K hk δ hd => ?_⟩
  filter_upwards [tail_bound h₀ hd,tail_bound h₁ hd,tail_bound h₂ hd] with R hR hS hT
  exact ⟨⟨fun x => (h x).1.trans hk,hR⟩,⟨fun x => (h x).2.1.trans hk,hS⟩,
    ⟨fun x => (h x).2.2.trans hk,hT⟩⟩

#print axioms gaussian_control
end Unified.Theory09

namespace Unified.Theory09

open Polynomial
/-- Both pure second derivatives converge on the whole plane for the same
sequence of finite tensors. Their values stay bounded by one before weighting. -/
theorem gaussian_tensors {t : ℝ} (ht : 0 < t) (y : ℝ)
    {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (hb : ∀ x, |f x| ≤ 1)
    {B : ℝ} (hg' : ∀ x, |g x| ≤ B) (hh' : ∀ x, |h x| ≤ B) :
    let w := MildKernel.φ t y 0
    ∃ F : ℕ → ℝ → ℝ → ℝ, (∀ n, SmoothSum (F n)) ∧ (∀ n x z, |F n x z| ≤ 1) ∧
      (∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (f (x-z)))) ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        TendstoUniformly (fun n (q : ℝ × ℝ) =>
          deriv (deriv (fun x => w x * w q.2 *
            (if s = 1 then F n x q.2 else F n q.2 x))) q.1)
          (fun q => d2 w (fun _ => 1) f s 1 q.1 q.2) atTop := by
  let w := MildKernel.φ t y 0
  obtain ⟨A,hA⟩ := gaussian_control ht y
  obtain ⟨L,hl,hT⟩ := heat_window hf hg hh hb
  let K := max L (max B A)
  have hK : L ≤ K := le_max_left _ _
  have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKA : A ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n) : ε n ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold ε; positivity, by unfold ε; rw [div_le_iff₀ (by positivity)]; simp⟩
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aux (n : ℕ) : ∃ R : ℝ, (n:ℝ)+1 ≤ R ∧ WeightControl w K R (ε n) ∧
      WeightControl (deriv w) K R (ε n) ∧ WeightControl (deriv (deriv w)) K R (ε n) :=
    ((eventually_ge_atTop ((n:ℝ)+1)).and (hA K hKA _ (he n).1)).exists
  choose R hr h₀ h₁ h₂ using aux
  have hR (n) : 1 ≤ R n := le_trans (by simp) (hr n)
  choose p hp hu hjet hd using fun n => hT K hK (R n) (hR n) (ε n) (he n)
  let F := fun n => cutKernel (cut (R n)) (p n) (ε n)
  have hD (n) := hd n w (deriv w) (deriv (deriv w)) (ε n) (he n).1.le
    (fun x => (MildKernel.dx ht y x).differentiableAt.hasDerivAt)
    (fun x => (MildKernel.dxx ht y x).differentiableAt.hasDerivAt)
    (h₀ n) (h₁ n) (h₂ n) (fun t => (hg' t).trans hKB) (fun t => (hh' t).trans hKB)
  refine ⟨F,hp,hu,?_,?_⟩
  · intro x z
    have hsmall (n : ℕ) (hn : max |x| |z| < R n) : |F n x z - f (x-z)| ≤ 2*ε n := by
      have hh' := (cut_data (hR n)).2.2
      have hx := (max_lt_iff.mp hn).1
      have hz := (max_lt_iff.mp hn).2
      have he' := (he n).1
      have happrox := (hjet n (x-z) (abs_le.mp ((abs_sub x z).trans
        (by linarith [hR n,hx,hz])))).1
      unfold F cutKernel
      rw [hh'.inner _ hx,hh'.inner _ hz,one_mul,one_mul,
        show (p n).eval (x-z)/(1+ε n)-f (x-z) =
          ((p n).eval (x-z)-f (x-z)-ε n*f (x-z))/(1+ε n) by field_simp; ring,
        abs_div,abs_of_pos (by positivity : 0 < 1+ε n)]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans ((abs_sub _ _).trans ?_)
      rw [abs_mul,abs_of_pos he']
      linarith [mul_le_mul_of_nonneg_left (hb (x-z)) he'.le]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht' := he0.const_mul 2
    rw [mul_zero] at ht'
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max |x| |z|))]
      with n hn
    rw [Real.norm_eq_abs]
    exact hsmall n (by linarith [hr n])
  · intro s hs
    rw [Metric.tendstoUniformly_iff]
    intro d hd'
    let err (a : ℝ) := 9*(K^2 * (K^2 * (a * (1+K))) + a*K * (K^2*(K+1) + K^2*K))
    have herr : Tendsto (fun n => err (ε n)) atTop (𝓝 0) := by
      have ht' : Continuous err := by unfold err; fun_prop
      simpa [err, Function.comp_def] using (ht'.tendsto 0).comp he0
    filter_upwards [herr.eventually (gt_mem_nhds hd')] with n hn
    intro q
    rw [dist_comm,Real.dist_eq]
    have heq : (fun x => w x * w q.2 * (if s = 1 then F n x q.2 else F n q.2 x)) =
        (fun x => w x * w q.2 * (cut (R n) x * cut (R n) q.2 * (p n).eval (s*(x-q.2)) / (1+ε n))) := by
      funext x
      rcases hs with rfl|rfl
      · simp [F,cutKernel]
      · simp [F,cutKernel,show (-1:ℝ) ≠ 1 by norm_num,mul_comm (cut (R n) q.2)]
    rw [heq]
    exact (hD n s hs q.1 q.2).trans_lt hn
end Unified.Theory09
#print axioms Unified.Theory09.gaussian_tensors
