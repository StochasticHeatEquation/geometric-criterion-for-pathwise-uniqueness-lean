import Unified.HeatStart
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/- weak-start-heat-convergence-proof -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified.HeatStart
open scoped Topology InnerProductSpace
namespace SHEUnified.Group24.WeakHeat
set_option maxHeartbeats 800000

abbrev FM := FiniteMeasure ℝ
abbrev time (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)
def cyl (T : ℝ) := (time T).prod (volume : Measure ℝ)
abbrev HT (T : ℝ) := Lp ℝ 2 (cyl T)
def u (μ : FM) (p : ℝ × ℝ) := evolve μ p.1 p.2
def cap (t : ℝ) := heatKernel t 0
def w (μ : FM) (p : ℝ × ℝ) := cap p.1 * u μ p
def m (μ : FM) := μ.toMeasure.real univ
variable {T : ℝ} {μ : FM} {ν : ℕ → FM}

theorem point (h : Tendsto ν atTop (𝓝 μ)) (p : ℝ × ℝ) :
    Tendsto (fun i => u (ν i) p) atTop (𝓝 (u μ p)) := by
  by_cases ht : 0 < p.1
  · exact FiniteMeasure.tendsto_integral_of_continuous_of_norm_le (heatKernel p.1 0)
      (f := fun y => heatKernel p.1 (p.2-y))
      ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id))
      (fun y => by rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]; exact heatKernel_le_at_zero ht _) h
  · simp [u,evolve,heatKernel,ht]

theorem mass_lim (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun i => m (ν i)) atTop (𝓝 (m μ)) := by
  have H := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le 1
    (f := fun _ : ℝ => (1:ℝ)) continuous_const (fun _ => by simp) h
  simpa [m, integral_const] using H

theorem u_meas (μ : FM) : Measurable (u μ) := by
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ => heatKernel q.1.1 (q.1.2 - q.2)) := by
    unfold heatKernel
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
      (by fun_prop) measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ.toMeasure)).measurable

theorem cap_meas : Measurable cap := by
  unfold cap heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

theorem cap_int (hT : 0 < T) : Integrable cap (time T) := by
  have h : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (time T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num)
  refine (h.const_mul (Real.sqrt (2*Real.pi))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht
  dsimp only [cap,heatKernel]
  rw [ite_eq_left ht.1, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
    Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  simp [mul_comm]

theorem u_bound (μ : FM) (p : ℝ × ℝ) : u μ p ≤ m μ * cap p.1 := by
  by_cases ht : 0 < p.1
  · have H := integral_mono (slice_integrable μ ht p.2)
      (integrable_const (heatKernel p.1 0)) (fun y => heatKernel_le_at_zero ht (p.2-y))
    rw [integral_const,smul_eq_mul] at H
    exact H
  · simp [u,evolve,cap,heatKernel,ht]

theorem wp (μ : FM) (p : ℝ × ℝ) : 0 ≤ w μ p :=
  mul_nonneg (heatKernel_nonneg _ _) (Unified.HeatStart.nonneg _ _ _)

theorem w_slice (μ : FM) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, w μ (t,x)) = cap t * m μ := by
  simp only [w,u,integral_const_mul,Unified.HeatStart.mass μ ht,m]

theorem wi (hT : 0 < T) (μ : FM) : Integrable (w μ) (cyl T) := by
  have hw : Measurable (w μ) := (cap_meas.comp measurable_fst).mul (u_meas μ)
  rw [cyl,integrable_prod_iff hw.aestronglyMeasurable]
  have he : ∀ᵐ t ∂time T, 0 < t :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := T))).mono
      fun _ ht => ht.1
  refine ⟨he.mono fun t ht => (Unified.HeatStart.integrable μ ht).const_mul (cap t),?_⟩
  refine ((cap_int hT).mul_const (m μ)).congr ?_
  filter_upwards [he] with t ht
  simp only [Real.norm_of_nonneg (wp μ _), w_slice μ ht]

theorem wm (hT : 0 < T) (μ : FM) :
    (∫ p, w μ p ∂cyl T) = (∫ t, cap t ∂time T) * m μ := by
  rw [cyl,integral_prod _ (wi hT μ),← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht
  exact w_slice μ ht.1

theorem heat_mem (hT : 0 < T) (μ : FM) : MemLp (u μ) 2 (cyl T) := by
  apply (memLp_two_iff_integrable_sq (u_meas μ).aestronglyMeasurable).mpr
  refine ((wi hT μ).const_mul (m μ)).mono'
    ((u_meas μ).pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
  exact (mul_le_mul_of_nonneg_right (u_bound μ p) (Unified.HeatStart.nonneg μ _ _)).trans_eq
    (mul_assoc _ _ _)

def field (hT : 0 < T) (μ : FM) : HT T := (heat_mem hT μ).toLp (u μ)

theorem field_ae (hT : 0 < T) (μ : FM) :
    field hT μ =ᵐ[cyl T] (fun p => ∫ y, heatKernel p.1 (p.2-y) ∂μ.toMeasure) :=
  (heat_mem hT μ).coeFn_toLp

theorem weighted (hT : 0 < T) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun i => ∫ p, |w (ν i) p - w μ p| ∂cyl T) atTop (𝓝 0) := by
  have hmin (i : ℕ) : Integrable (fun p => min (w (ν i) p) (w μ p)) (cyl T) :=
    (wi hT (ν i)).inf (wi hT μ)
  have H : Tendsto (fun i => ∫ p, min (w (ν i) p) (w μ p) ∂cyl T)
      atTop (𝓝 (∫ p, w μ p ∂cyl T)) := by
    refine tendsto_integral_of_dominated_convergence (w μ)
      (fun i => (hmin i).aestronglyMeasurable) (wi hT μ) ?_ ?_
    · intro i
      filter_upwards with p
      rw [Real.norm_of_nonneg (le_min (wp (ν i) p) (wp μ p))]
      exact min_le_right _ _
    · filter_upwards with p
      have hu : Tendsto (fun i => w (ν i) p) atTop (𝓝 (w μ p)) :=
        (point h p).const_mul _
      simpa only [min_self] using hu.min (tendsto_const_nhds (x := w μ p))
  have Hm : Tendsto (fun i => ∫ p, w (ν i) p ∂cyl T) atTop (𝓝 (∫ p, w μ p ∂cyl T)) := by
    simp_rw [wm hT]
    exact (mass_lim h).const_mul _
  have ha (i : ℕ) :
      (∫ p, |w (ν i) p - w μ p| ∂cyl T) =
        (∫ p, w (ν i) p ∂cyl T) + (∫ p, w μ p ∂cyl T) -
        2 * ∫ p, min (w (ν i) p) (w μ p) ∂cyl T := by
    rw [← integral_add' (wi hT (ν i)) (wi hT μ),← integral_const_mul,
      ← integral_sub' ((wi hT (ν i)).add (wi hT μ)) ((hmin i).const_mul 2)]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Pi.add_apply,Pi.sub_apply]
    rcases le_total (w (ν i) p) (w μ p) with e|e
    · rw [min_eq_left e, abs_of_nonpos (sub_nonpos.mpr e)]; ring
    · rw [min_eq_right e, abs_of_nonneg (sub_nonneg.mpr e)]; ring
  simp_rw [ha]
  have hh := (Hm.add (tendsto_const_nhds (x := ∫ p, w μ p ∂cyl T))).sub (H.const_mul 2)
  rw [show ∀ x : ℝ, x + x - 2*x = 0 by intro x; ring] at hh
  exact hh

theorem strong (hT : 0 < T) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun i => field hT (ν i)) atTop (𝓝 (field hT μ)) := by
  obtain ⟨B,hB⟩ := (mass_lim h).bddAbove_range
  let C := max B (m μ)
  have hC : 0 ≤ C := le_trans (show 0 ≤ m μ from measureReal_nonneg) (le_max_right _ _)
  have ub {η : FM} (he : m η ≤ C) (p : ℝ × ℝ) : u η p ≤ C*cap p.1 :=
    (u_bound η p).trans (mul_le_mul_of_nonneg_right he (heatKernel_nonneg _ _))
  have cmp (i : ℕ) : ‖field hT (ν i) - field hT μ‖^2 ≤
      C * ∫ p, |w (ν i) p - w μ p| ∂cyl T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    have hd : Integrable (fun p => |w (ν i) p - w μ p|) (cyl T) :=
      ((wi hT _).sub (wi hT _)).abs
    refine integral_mono_of_nonneg ?_ (hd.const_mul C) ?_
    · filter_upwards with p
      exact real_inner_self_nonneg
    filter_upwards [Lp.coeFn_sub (field hT (ν i)) (field hT μ),
      (heat_mem hT (ν i)).coeFn_toLp, (heat_mem hT μ).coeFn_toLp] with p hsub ha hb
    have a := ub (η := ν i) ((hB (mem_range_self i)).trans (le_max_left _ _)) p
    have b := ub (η := μ) (le_max_right _ _) p
    have ac : |u (ν i) p-u μ p| ≤ C*cap p.1 := by
      have hv : 0 ≤ u (ν i) p := Unified.HeatStart.nonneg _ _ _
      have hw : 0 ≤ u μ p := Unified.HeatStart.nonneg _ _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    change _ ≤ C * |w (ν i) p - w μ p|
    change field hT (ν i) p = u (ν i) p at ha
    change field hT μ p = u μ p at hb
    rw [hsub,Pi.sub_apply,ha,hb,real_inner_self_eq_norm_sq,Real.norm_eq_abs,pow_two,
      w,w,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ cap p.1 from heatKernel_nonneg _ _),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ac (abs_nonneg _)
  have hw := (weighted hT h).const_mul C
  rw [mul_zero] at hw
  have hs := squeeze_zero (fun i => sq_nonneg _) cmp hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem uniform_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) (P : ℕ → E →L[ℝ] E)
    (hc : ∀ k v, ‖P k v‖ ≤ ‖v‖) (hs : ∀ v, Tendsto (fun k => P k v) atTop (𝓝 v)) :
    Tendsto (fun k => ⨆ i, ‖x i - P k (x i)‖) atTop (𝓝 0) := by
  have lim (v : E) : Tendsto (fun k => ‖v - P k v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub (hs v)).norm
  obtain ⟨B,hB⟩ := hx.norm.bddAbove_range
  have bdd (k : ℕ) : BddAbove (range (fun i => ‖x i - P k (x i)‖)) := by
    refine ⟨B+B,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (norm_sub_le _ _).trans
      (add_le_add (hB (mem_range_self i)) ((hc k _).trans (hB (mem_range_self i))))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/4 := by linarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx (ε/4) he
  have small : ∀ᶠ k in atTop, ∀ i ∈ Finset.range N, ‖x i - P k (x i)‖ < ε/4 :=
    (eventually_all_finset _).mpr fun i _ => (lim _).eventually (gt_mem_nhds he)
  filter_upwards [small,(lim a).eventually (gt_mem_nhds he)] with k hk hk'
  have h0 : 0 ≤ ⨆ i, ‖x i - P k (x i)‖ :=
    (norm_nonneg _).trans (le_ciSup (bdd k) 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  refine lt_of_le_of_lt (b := 3*(ε/4)) (ciSup_le ?_) (by linarith)
  intro i
  by_cases hi : i < N
  · linarith [hk i (Finset.mem_range.mpr hi)]
  have ha := hN i (le_of_not_gt hi)
  rw [dist_eq_norm] at ha
  have eq : x i - P k (x i) = (x i - a) + (a-P k a) - P k (x i-a) := by
    rw [map_sub]
    abel
  rw [eq]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hc k _)).trans (by linarith))

theorem weak_start_heat_convergence (hT : 0 < T) (h : Tendsto ν atTop (𝓝 μ))
    (S : ℕ → Submodule ℝ (HT T)) [∀ k, (S k).HasOrthogonalProjection]
    (hs : ∀ v, Tendsto (fun k => (S k).starProjection v) atTop (𝓝 v)) :
    Tendsto (fun i => field hT (ν i)) atTop (𝓝 (field hT μ)) ∧
    Tendsto (fun k => ⨆ i, ‖field hT (ν i) - (S k).starProjection (field hT (ν i))‖)
      atTop (𝓝 0) :=
  ⟨strong hT h, uniform_projection (strong hT h) (fun k => (S k).starProjection)
    (fun k => (S k).norm_starProjection_apply_le) hs⟩

theorem weak_start_heat_convergence_finite (hT : 0 < T) (h : Tendsto ν atTop (𝓝 μ))
    (S : ℕ → Submodule ℝ (HT T)) (_hmono : Monotone S)
    [∀ k, FiniteDimensional ℝ (S k)]
    (hs : ∀ v, Tendsto (fun k => (S k).starProjection v) atTop (𝓝 v)) :
    Tendsto (fun i => field hT (ν i)) atTop (𝓝 (field hT μ)) ∧
    Tendsto (fun k => ⨆ i, ‖field hT (ν i) - (S k).starProjection (field hT (ν i))‖)
      atTop (𝓝 0) :=
  weak_start_heat_convergence hT h S hs

end SHEUnified.Group24.WeakHeat
end
