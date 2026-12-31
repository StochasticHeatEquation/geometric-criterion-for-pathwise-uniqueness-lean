import Unified.Laplace30.LawInputs
import Unified.Local18.OrderedHeat
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded convex functions on the positive measure cone decrease on
every positive ray. Compactly supported continuous spatial tests suffice
for ALL bounded nonnegative Borel tests using the ordinary heat mean. -/

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local18 Unified.Local18.Focus
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

theorem StartConvex.decreases {G : State → ℝ} (hg : StartConvex G)
    (h0 : ∀ μ, 0 ≤ G μ) (h1 : ∀ μ, G μ ≤ 1) : Decreases G := by
  intro μ ν h
  by_contra! bad
  let a : ℝ := (G ν - G μ) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr bad)
  have hb : a ≤ 1 := by unfold a; linarith [h0 μ,h1 ν]
  let p := a.toNNReal
  let q := (1-a).toNNReal
  have ep : (p:ℝ) = a := Real.coe_toNNReal a ha.le
  have eq : (q:ℝ) = 1-a := Real.coe_toNNReal _ (sub_nonneg.mpr hb)
  have hp : p ≠ 0 := by
    have ep' : 0 < (p:ℝ) := by rw [ep]; exact ha
    exact (NNReal.coe_pos.mp ep').ne'
  have hpq : p + q = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_add,ep,eq,NNReal.coe_one]
    ring
  let δ := variationState ν μ
  have en : δ + μ = ν := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add]
    exact (ordered_sum h).symm
  let z := p⁻¹ • δ + μ
  have ez : p • z + q • μ = ν := by
    unfold z
    rw [smul_add,smul_smul,mul_inv_cancel₀ hp,one_smul,add_assoc,← add_smul,hpq,
      one_smul,en]
  have hconv := hg z μ p q hpq
  rw [ez,ep,eq] at hconv
  have hgap : G ν ≤ a + G μ := by
    nlinarith [mul_le_mul_of_nonneg_left (h1 z) ha.le,mul_nonneg ha.le (h0 μ)]
  unfold a at hgap
  linarith

theorem OrdinaryMean.null_transfer {P : Terminal} {t : ℝ} (hm : OrdinaryMean P t)
    {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) (μ : State) :
    ∀ᵐ η ∂P μ, ∀ᵐ x ∂η.toMeasure, p x := by
  let N := toMeasurable volume {x | ¬p x}
  have mn : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : volume N = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  let g := N.indicator (fun _ => (1:ℝ))
  have hg : Test g 1 := by
    refine ⟨measurable_const.indicator mn,indicator_nonneg (fun _ _ => zero_le_one),?_⟩
    intro x
    by_cases hx : x ∈ N
    · exact (indicator_of_mem hx (fun _ => (1:ℝ))).le
    · simp [g,indicator_of_notMem hx]
  have hs : smooth t g = fun _ => 0 := by
    funext x
    rw [smooth_original]
    apply integral_eq_zero_of_ae
    have ho : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ N := by simpa [ae_iff] using hn
    filter_upwards [ho] with y hy
    simp [g,indicator_of_notMem hy]
  obtain ⟨hi,he⟩ := hm μ g 1 hg
  rw [hs,integral_zero] at he
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg.obs_nn) hi).mp he
  filter_upwards [hz] with η hη
  change (∫ x, N.indicator (fun _ => (1:ℝ)) x ∂η.toMeasure) = 0 at hη
  rw [integral_indicator mn,setIntegral_const,smul_eq_mul,mul_one,measureReal_eq_zero_iff] at hη
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable volume _) hη)

theorem Test.spatial_approx {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Test (g n) L ∧ Continuous (g n) ∧ HasCompactSupport (g n)) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let w := fun x : ℝ => heatKernel 1 (0-x)
  have cw : Continuous w :=
    (continuous_heatKernel zero_lt_one).comp (continuous_const.sub continuous_id)
  have pw : ∀ x, 0 < w x := fun _ => heatKernel_pos zero_lt_one _
  have iw : Integrable w volume := integrable_heatKernel_sub zero_lt_one 0
  have ib : ∀ᵐ x ∂(volume : Measure ℝ), ‖f x‖ ≤ L := ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hf.nonneg x)]
    exact hf.bound x
  have hi : Integrable (w*f) volume := iw.mul_bdd hf.measurable.aestronglyMeasurable ib
  obtain ⟨ε,_,he,hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0:ℝ≥0∞) < 1)
  choose g hg ge cg ig using fun n =>
    (memLp_one_iff_integrable.mpr hi).exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.one_ne_top (he n).1.ne'
  have hg0 : Tendsto (fun n => eLpNorm (g n - w*f) 1 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) ?_
    intro n
    change eLpNorm (g n - w*f) 1 volume ≤ ε n
    rw [eLpNorm_sub_comm]
    exact ge n
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg0).exists_seq_tendsto_ae
  have hL := (hf.nonneg 0).trans (hf.bound 0)
  let k := fun n x => max 0 (min L (g (φ n) x / w x))
  refine ⟨k,?_,?_⟩
  · intro n
    have ck : Continuous (k n) :=
      continuous_const.max (continuous_const.min ((cg _).div cw fun x => (pw x).ne'))
    refine ⟨⟨ck.measurable,fun _ => le_max_left ..,fun _ =>
      max_le hL (min_le_left ..)⟩,ck,(hg (φ n)).mono ?_⟩
    intro x hx
    change g (φ n) x ≠ 0
    intro e
    apply hx
    simp [k,e,min_eq_right hL]
  · filter_upwards [hφ] with x hx
    have hdiv := hx.div_const (w x)
    rw [Pi.mul_apply,mul_div_cancel_left₀ _ (pw x).ne'] at hdiv
    have ht := (tendsto_const_nhds (x := (0:ℝ))).max
      ((tendsto_const_nhds (x := L)).min hdiv)
    rw [min_eq_right (hf.bound x),max_eq_right (hf.nonneg x)] at ht
    exact ht

theorem all_borel_order {P : Terminal} {v : ℝ}
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (hm : OrdinaryMean P v)
    (hc : ∀ g L, Test g L → Continuous g → HasCompactSupport g →
      StartConvex (value P g) ∧ Multiplies (value P g))
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    StartConvex (value P f) ∧ Multiplies (value P f) ∧ Decreases (value P f) := by
  obtain ⟨g,hg,hlim⟩ := hf.spatial_approx
  obtain ⟨hconv,hprod⟩ := order_test_limit hp hf g (fun n => (hg n).1)
    (hm.null_transfer hlim) (fun n => hc _ _ (hg n).1 (hg n).2.1 (hg n).2.2)
  refine ⟨hconv,hprod,hconv.decreases (value_nn P f) ?_⟩
  intro μ
  letI := hp μ
  exact hf.value_le P μ

end Unified.Laplace30
