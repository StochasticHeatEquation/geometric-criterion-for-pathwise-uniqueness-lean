import Unified.Theory09.ExpNoise

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {W : Measure ℝ} [SFinite W] {b d : ℝ → ℝ}

def prefixHeat (W : Measure ℝ) (b : ℝ → ℝ) (r : ℝ) :=
  ∫ s in Iic r, b s ∂W

theorem drift_order {A : Type*} [MeasurableSpace A] {N : Measure A} [SFinite N]
    {f : A → ℝ} {r : A → ℝ} (hr : Measurable r) (hb : Integrable b W) (hf : Integrable f N) :
    Integrable (fun p => prefixHeat W b (r p) * f p) N ∧
    Integrable (fun s => (∫ p in {p | r p < s}, f p ∂N) * b s) W ∧
    (∫ s, b s ∂W) * (∫ p, f p ∂N) =
      (∫ p, prefixHeat W b (r p) * f p ∂N) +
      (∫ s, (∫ p in {p | r p < s}, f p ∂N) * b s ∂W) := by
  let E := {z : ℝ × A | z.1 ≤ r z.2}
  have hm : MeasurableSet E := measurableSet_le measurable_fst (hr.comp measurable_snd)
  let H := fun z : ℝ × A => b z.1 * f z.2
  have hi : Integrable H (W.prod N) := hb.mul_prod hf
  have h₁ := hi.indicator hm
  have h₂ := hi.indicator hm.compl
  have e₁ : (fun p => ∫ s, E.indicator H (s,p) ∂W) =
      fun p => prefixHeat W b (r p) * f p := by
    funext p
    rw [prefixHeat,← integral_mul_const,← integral_indicator measurableSet_Iic]
    rfl
  have e₂ : (fun s => ∫ p, Eᶜ.indicator H (s,p) ∂N) =
      fun s => (∫ p in {p | r p < s}, f p ∂N) * b s := by
    funext s
    rw [← integral_mul_const,← integral_indicator (measurableSet_lt hr measurable_const)]
    apply integral_congr_ae
    filter_upwards with p
    simp only [E,H,indicator,mem_compl_iff,mem_ofPred_eq,not_le,mul_comm (f p)]
  rw [← e₁,← e₂]
  refine ⟨h₁.integral_prod_right,h₂.integral_prod_left,?_⟩
  rw [← integral_prod_symm _ h₁,← integral_prod _ h₂,← integral_add h₁ h₂,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ E <;> simp [h,H]

theorem drift_pair [NullSingletonClass W] (hb : Integrable b W) (hd : Integrable d W) :
    (∫ s, b s ∂W) * (∫ s, d s ∂W) =
      (∫ s, prefixHeat W b s * d s ∂W) + (∫ s, prefixHeat W d s * b s ∂W) := by
  rw [(drift_order measurable_id hb hd).2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  change (∫ r in Iio s, d r ∂W) * _ = _
  exact congrArg (· * b s) (setIntegral_congr_set Iio_ae_eq_Iic)

variable {N : Measure Point} [SFinite N] {f : Point → ℝ} {a : Index}

theorem drift_marks (hb : Integrable b W) (hf : Integrable f N) :
    Integrable (fun p : Point => prefixHeat W b p.1 * f p) N ∧
    Integrable (fun s : ℝ => earlier N f s.toNNReal * b s) W ∧
    (∫ s, b s ∂W) * (∫ p, f p ∂N) =
      (∫ p : Point, prefixHeat W b p.1 * f p ∂N) +
      (∫ s : ℝ, earlier N f s.toNNReal * b s ∂W) := by
  have he (s : ℝ) : {p : Point | (p.1:ℝ) < s} = {p : Point | p.1 < s.toNNReal} := by
    ext p
    exact Real.lt_toNNReal_iff_coe_lt.symm
  have h := drift_order (r := fun p : Point => (p.1:ℝ))
    (NNReal.continuous_coe.measurable.comp measurable_fst) hb hf
  simp_rw [he] at h
  exact h

theorem drift_compensated (hb : Integrable b W) (hf : Integrable f N)
    (hi : Integrable f (intensity a)) :
    Integrable (fun s : ℝ => rawPast a N f s.toNNReal * b s) W ∧
    (∫ s, b s ∂W) * compensatedTotal a N f =
      compensatedTotal a N (fun p => prefixHeat W b p.1 * f p) +
      (∫ s : ℝ, rawPast a N f s.toNNReal * b s ∂W) := by
  obtain ⟨_,h₁,e₁⟩ := drift_marks hb hf
  obtain ⟨_,h₂,e₂⟩ := drift_marks hb hi
  simp only [rawPast,sub_mul,compensatedTotal]
  refine ⟨h₁.sub h₂,?_⟩
  rw [mul_sub,e₁,e₂,integral_sub h₁ h₂]
  ring

end Unified.Theory09
