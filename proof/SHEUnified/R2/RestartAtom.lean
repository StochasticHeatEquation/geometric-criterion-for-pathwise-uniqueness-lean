import Unified.Theory10.Causal
import Unified.Theory10.HeatTest
import Unified.ConvPair

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Conv
open scoped Unified.Conv
set_option maxHeartbeats 800000

theorem future_start_projection
    (T s r : ℝ≥0) (hr : s ≤ r) (y : ℝ) :
    past s (Conv.atom T r y) = 0 := by
  apply Lp.ext
  filter_upwards [past_ae s (Conv.atom T r y),Conv.atom_ae T r y,
    Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp hk hz
  rw [hp,hz,Pi.zero_apply]
  by_cases hs : p ∈ (Prod.fst ⁻¹' Iic (s:ℝ) : Set (ℝ × ℝ))
  · have ht : p.1 ≤ (r : ℝ) := (show p.1 ≤ (s : ℝ) from hs).trans (NNReal.coe_le_coe.mpr hr)
    rw [indicator_of_mem hs,hk,ite_eq_right (mt And.left (not_lt.mpr ht))]
  exact indicator_of_notMem hs _

theorem restart_atom_integrable
    (T s r : ℝ≥0) (hr : r < s) (y : ℝ) :
    Integrable (fun z => heatKernel ((s : ℝ) - r) (y-z) • Conv.atom T s z) := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  have hm : Measurable (Conv.atom T s) :=
    Measurable.of_uncurry_left (f := Conv.atom T) (x := s) (Conv.measurable_atom T)
  exact (integrable_heatKernel_sub (sub_pos.mpr (NNReal.coe_lt_coe.mpr hr)) y).smul_bdd
    C hm.aestronglyMeasurable (ae_of_all _ (hC s))

/-- The future part of every heat column emitted before the deterministic
cut is the heat column emitted by its evolved mass at the cut. -/
theorem restart_atom
    (T s r : ℝ≥0) (hr : r < s) (y : ℝ) :
    Conv.atom T r y - past s (Conv.atom T r y) =
      ∫ z, heatKernel ((s : ℝ) - r) (y-z) • Conv.atom T s z := by
  let V (z : ℝ × ℝ × ℝ) := heatKernel ((s : ℝ) - r) (y-z.1) *
    (if (s:ℝ) < z.2.1 ∧ z.2.1 < (T:ℝ) then heatKernel (z.2.1-s) (z.1-z.2.2) else 0)
  have hm : Measurable V := by
    have mk (f g : ℝ × ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
        Measurable (fun z => heatKernel (f z) (g z)) := by
      unfold heatKernel
      refine Measurable.ite (measurableSet_lt measurable_const hf) ?_ measurable_const
      fun_prop
    have ht : Measurable (fun z : ℝ × ℝ × ℝ => z.2.1) := measurable_snd.fst
    exact (mk _ _ measurable_const (measurable_const.sub measurable_fst)).mul
      (Measurable.ite (ht (measurableSet_Ioo (a := (s:ℝ)) (b := (T:ℝ))))
        (mk _ _ (ht.sub measurable_const) (measurable_fst.sub measurable_snd.snd)) measurable_const)
  have hv (z : ℝ) : (fun p => V (z,p)) =ᵐ[volume]
      ⇑(heatKernel ((s : ℝ) - r) (y-z) • Conv.atom T s z) := by
    filter_upwards [Conv.atom_ae T s z,
      Lp.coeFn_smul (heatKernel ((s : ℝ) - r) (y-z)) (Conv.atom T s z)] with p hk h
    rw [h,Pi.smul_apply,hk,smul_eq_mul]
  have he := Parametric.integral_ae (restart_atom_integrable T s r hr y) hm hv
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Conv.atom T r y) (past s (Conv.atom T r y)),
    past_ae s (Conv.atom T r y),Conv.atom_ae T r y,he] with p hd hp hk hi
  rw [hd,Pi.sub_apply,hp,← hi]
  by_cases hs : p.1 ≤ (s : ℝ)
  · rw [indicator_of_mem (show p ∈ (Prod.fst ⁻¹' Iic (s:ℝ) : Set (ℝ × ℝ)) from hs),
      sub_self]
    simp [V,not_lt.mpr hs]
  rw [indicator_of_notMem (show p ∉ (Prod.fst ⁻¹' Iic (s:ℝ) : Set (ℝ × ℝ)) from hs),
      sub_zero,hk]
  have hh := lt_of_not_ge hs
  have h1 := NNReal.coe_lt_coe.mpr hr
  by_cases ht : p.1 < (T : ℝ)
  · simp only [V,ite_eq_left (And.intro hh ht),ite_eq_left (And.intro (h1.trans hh) ht)]
    rw [integral_heatKernel_mul_heatKernel (sub_pos.mpr h1) (sub_pos.mpr hh),
      show (s:ℝ) - r + (p.1 - s) = p.1 - r by ring]
  simp [V,ht]

def restartTest
    (T s : ℝ≥0) (x : Space) (y : ℝ) := ⟪x,Conv.atom T s y⟫

theorem restart_test_bound
    (T s : ℝ≥0) (x : Space) :
    Measurable (restartTest T s x) ∧ ∃ B : ℝ, ∀ y, ‖restartTest T s x y‖ ≤ B := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  have hm : Measurable (Conv.atom T s) :=
    Measurable.of_uncurry_left (f := Conv.atom T) (x := s) (Conv.measurable_atom T)
  have hcont : Continuous (fun y : Space => ⟪x,y⟫) := continuous_const.inner continuous_id
  refine ⟨hcont.measurable.comp hm,‖x‖ * C,fun y => ?_⟩
  exact (norm_inner_le_norm (𝕜 := ℝ) x (Conv.atom T s y)).trans
    (mul_le_mul_of_nonneg_left (hC s y) (norm_nonneg _))

theorem restart_test_value
    (T s r : ℝ≥0) (hr : r ≤ s) (x : Space) (y : ℝ) :
    ⟪x - past s x,Conv.atom T r y⟫ = heatTest s (restartTest T s x) (r,y) := by
  rw [inner_sub_left,past_inner,← inner_sub_right]
  rcases hr.eq_or_lt with rfl | hl
  · rw [future_start_projection _ _ _ le_rfl,sub_zero]
    simp [heatTest,restartTest]
  rw [restart_atom T s r hl,← integral_inner (restart_atom_integrable T s r hl y)]
  simp only [heatTest,ite_eq_right hl.ne,backwardTest,restartTest,real_inner_smul_right]

end SHEUnified.R2
