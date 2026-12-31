import Unified.ResolveSourceBand
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Shift Occup

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j q r : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {T : ℝ≥0}

namespace Source

private lemma line (h : RandomPaths P F a ξ X u) (hj : 1 ≤ j) (hjq : j ≤ q) (x : ℝ)
    {C : ℝ≥0∞} (hx : (∫⁻ s, ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P ∂times T) ≤ C) :
    (∫⁻ z, (u z.1.toNNReal z.2 x : ℝ≥0∞)^j ∂joint P T) ≤ joint P T univ + C := by
  refine le_trans (b:=∫⁻ z, 1 + (u z.1.toNNReal z.2 x : ℝ≥0∞)^q ∂joint P T)
    (lintegral_mono fun z => ?_) ?_
  · rcases le_total (u z.1.toNNReal z.2 x : ℝ≥0∞) 1 with hz|hz
    · exact le_add_right (ENNReal.rpow_le_one hz (zero_le_one.trans hj))
    · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le hz hjq)
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
  apply add_le_add_right
  have hm' := ((meas_field h).comp (measurable_id.prodMk (measurable_const (a:=x)))).ennreal_ofReal
  simp only [Function.comp_def, id_eq,ENNReal.ofReal_coe_nnreal] at hm'
  rw [joint,lintegral_prod _ (hm'.pow_const q).aemeasurable]
  exact hx


theorem dom (h : RandomPaths P F a ξ X u) (hj : 1 ≤ j) (hjq : j ≤ q)
    (hb : UniformMoments P u q) (T : ℝ≥0) {w : ℝ → ℝ}
    (hw : Measurable w) (hi : Integrable w) (hw0 : ∀ x, 0 ≤ w x) :
    Integrable (fun p : (ℝ × Ω) × ℝ =>
      w p.2 * (u p.1.1.toNNReal p.1.2 p.2 : ℝ)^j) ((joint P T).prod volume) := by
  rcases (show 0 ≤ T from zero_le).eq_or_lt with ht|ht
  · subst T; simp [joint,times]
  obtain ⟨C,hC,hb⟩ := hb T ht
  have hm := (hw.comp (measurable_snd (α:=ℝ × Ω))).mul ((meas_field h).pow_const j)
  change Measurable (fun p : (ℝ × Ω) × ℝ => w p.2 * (u p.1.1.toNNReal p.1.2 p.2 : ℝ)^j) at hm
  have hn (p : (ℝ × Ω) × ℝ) : 0 ≤ w p.2 * (u p.1.1.toNNReal p.1.2 p.2 : ℝ)^j :=
    mul_nonneg (hw0 p.2) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (b:=∫⁻ x, ENNReal.ofReal (w x) * ((joint P T) univ + C))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [hb] with x hx
    simp only [ENNReal.ofReal_mul (hw0 x),← ENNReal.ofReal_rpow_of_nonneg
      (NNReal.coe_nonneg _) (zero_le_one.trans hj),ENNReal.ofReal_coe_nnreal]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (line (T:=T) h hj hjq x hx) _
  · rw [lintegral_mul_const _ hw.ennreal_ofReal]
    exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_ofReal
      (ae_of_all _ hw0)).mp hi.2) (by finiteness)

theorem sections (h : RandomPaths P F a ξ X u) (hj : 1 ≤ j) (hjq : j ≤ q)
    (hb : UniformMoments P u q) (T : ℝ≥0) {w : ℝ → ℝ}
    (hw : Measurable w) (hi : Integrable w) (hw0 : ∀ x, 0 ≤ w x) :
    Integrable (fun z : ℝ × Ω × ℝ => w z.2.2 * (u z.1.toNNReal z.2.1 z.2.2 : ℝ)^j)
      ((times T).prod (P.prod volume)) := by
  have hm := (meas_field h).comp (show Measurable
      (fun z : ℝ × Ω × ℝ => ((z.1,z.2.1),z.2.2)) by fun_prop)
  have hw' := (hw.comp measurable_snd.snd).mul (hm.pow_const j)
  exact ((measurePreserving_prodAssoc (times T) P volume).integrable_comp
    hw'.aestronglyMeasurable).mp (dom h hj hjq hb T hw hi hw0)
end Source
end Unified.Resolve
