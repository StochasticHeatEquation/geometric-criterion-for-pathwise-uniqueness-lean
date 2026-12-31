import Unified.LinearInputs16.KilledSemigroup
import Unified.LinearInputs16.AnalyticRows
import SHEUnified.R2.FreeTestComposition
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2
set_option maxHeartbeats 250000

variable {D : Option (ℝ × ℝ)} {l s t : ℝ≥0} {f : ℝ → ℝ} {C a : ℝ}


private def transition (V : Window) (a : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  (V.trans canonicalWiener).comap (fun y => (a,y)) measurable_prodMk_left

private lemma law (V : Window) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    transition V (a+b) = (transition V b).comp (transition V a) := by
  apply ProbabilityTheory.Kernel.ext
  intro x
  apply Measure.ext
  intro U hU
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hU]
  simp only [transition, ProbabilityTheory.Kernel.comap_apply]
  simpa only [NNReal.coe_add,Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb] using
    canonical_trans_semigroup V a.toNNReal b.toNNReal x hU

/-- The original row identity, valid even for bounded tests not in L². -/
theorem test_comp (D : Option (ℝ × ℝ)) (hls : l < s) (hst : s < t)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) (y : ℝ) :
    stableTest D s (fun x => stableTest D t f (s,x)) (l,y) =
      stableTest D t f (l,y) := by
  cases D with
  | none => exact free_test_composition hst.le hf hb hls.le y
  | some I =>
    let V := openInterval I
    have ha := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hls.le)
    have hb' := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)
    have hi : Integrable f (V.trans canonicalWiener ((s:ℝ)-l+((t:ℝ)-s),y)) :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
    change Integrable f (transition V ((s:ℝ)-l+((t:ℝ)-s)) y) at hi
    rw [law V ha hb'] at hi
    simp only [stableTest,Window.test,ite_eq_right hls.ne,ite_eq_right hst.ne,
      ite_eq_right (hls.trans hst).ne,ite_eq_left hls,ite_eq_left hst,ite_eq_left (hls.trans hst)]
    change (∫ x, ∫ z, f z ∂transition V ((t:ℝ)-s) x ∂transition V ((s:ℝ)-l) y) =
      ∫ z, f z ∂transition V ((t:ℝ)-l) y
    rw [← ProbabilityTheory.Kernel.integral_comp hi,← law V ha hb',
      show (s:ℝ)-l+((t:ℝ)-s) = (t:ℝ)-l by ring]

lemma kt_bound (D : Option (ℝ × ℝ)) (d y x : ℝ) :
    0 ≤ stableKernel D d y x ∧ stableKernel D d y x ≤ heatKernel d (y-x) := by
  cases D with
  | none => exact ⟨heatKernel_nonneg _ _,le_rfl⟩
  | some I => exact ⟨(openInterval I).density_nonneg canonicalWiener (d,y) x,
      (openInterval I).density_le canonicalWiener (d,y) x⟩

/-- An integrable input weight with respect to an arbitrary sigma-finite source. -/
def flow (D : Option (ℝ × ℝ)) (μ : Measure ℝ) (b : ℝ → ℝ) (d x : ℝ) :=
  ∫ y, b y * stableKernel D d y x ∂μ

variable {μ : Measure ℝ} [SFinite μ] {b : ℝ → ℝ} {d : ℝ}

lemma flow_meas (D : Option (ℝ × ℝ)) (μ : Measure ℝ) [SFinite μ] (hm : Measurable b) :
    Measurable (fun p : ℝ × ℝ => flow D μ b p.1 p.2) := by
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      b p.2 * stableKernel D p.1.1 p.2 p.1.2) :=
    (hm.comp measurable_snd).mul ((stableKernel_joint D).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

omit [SFinite μ] in
lemma kernel_prod (D : Option (ℝ × ℝ)) (hd : 0 < d) (hm : Measurable b)
    (hi : Integrable b μ) :
    Integrable (fun p : ℝ × ℝ => b p.1 * stableKernel D d p.1 p.2) (μ.prod volume) := by
  have h : Measurable (fun p : ℝ × ℝ => b p.1 * heatKernel d (p.1-p.2)) :=
    (hm.comp measurable_fst).mul ((stableKernel_joint none).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hh : Integrable (fun p : ℝ × ℝ => b p.1 * heatKernel d (p.1-p.2)) (μ.prod volume) := by
    rw [integrable_prod_iff h.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (integrable_heatKernel_sub hd y).const_mul (b y),?_⟩
    refine hi.norm.congr (ae_of_all _ fun y => ?_)
    simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),integral_const_mul,
      integral_heatKernel_sub hd,mul_one]
  have hk : Measurable (fun p : ℝ × ℝ => b p.1 * stableKernel D d p.1 p.2) :=
    (hm.comp measurable_fst).mul ((stableKernel_joint D).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  refine hh.mono hk.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  simp only [norm_mul,Real.norm_of_nonneg (kt_bound D d p.1 p.2).1,
    Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (kt_bound D d p.1 p.2).2 (norm_nonneg _)

lemma flow_int (D : Option (ℝ × ℝ)) (hd : 0 < d) (hm : Measurable b)
    (hi : Integrable b μ) : Integrable (flow D μ b d) volume :=
  (kernel_prod D hd hm hi).integral_prod_right

theorem flow_test (D : Option (ℝ × ℝ)) (hlt : l < t)
    (hm : Measurable b) (hi : Integrable b μ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, flow D μ b ((t:ℝ)-l) x * f x) =
      ∫ y, b y * stableTest D t f (l,y) ∂μ := by
  have hp := kernel_prod D (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)) hm hi
  have ht := hp.mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => hb p.2)
  simp only [flow,← integral_mul_const]
  rw [← integral_integral_swap (f:=fun y x =>
    b y * stableKernel D ((t:ℝ)-l) y x * f x) ht]
  apply integral_congr_ae
  filter_upwards with y
  rw [stable_test_kernel D hlt,← integral_const_mul]
  simp only [mul_assoc]

/-- Time integration includes the undamped case without division. -/
theorem exp_integral {l t : ℝ} (h : l ≤ t) (a c : ℝ) :
    Real.exp (-a * (t-l)) * c +
      a * (∫ r in Ioc l t, Real.exp (-a * (r-l)) * c) = c := by
  have hd (r : ℝ) : HasDerivAt (fun u => Real.exp (-a * (u-l)) * c)
      (-a * (Real.exp (-a * (r-l)) * c)) r := by
    convert (((hasDerivAt_id' r).sub_const l).const_mul (-a)).exp.mul_const c using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=l) (b:=t) (fun r _ => hd r)
    ((show Continuous (fun r => -a * (Real.exp (-a * (r-l)) * c)) by fun_prop).intervalIntegrable l t)
  rw [intervalIntegral.integral_of_le h,integral_const_mul,sub_self,mul_zero,Real.exp_zero,one_mul] at he
  linarith

end Unified.Theory11.Damping07

#print axioms Unified.Theory11.Damping07.test_comp
#print axioms Unified.Theory11.Damping07.flow_test
#print axioms Unified.Theory11.Damping07.exp_integral
