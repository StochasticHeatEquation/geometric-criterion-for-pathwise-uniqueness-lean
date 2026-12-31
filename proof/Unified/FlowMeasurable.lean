import Unified.Damp

open MeasureTheory Set SheTheorem
noncomputable section
namespace Unified.Absorption
abbrev Start := FiniteMeasure ℝ
abbrev Family := Start → ℝ → ℝ → ℝ
def Joint (b : Family) := Measurable (fun p : Start × ℝ × ℝ => b p.1 p.2.1 p.2.2)
theorem Joint.sectionMeas {b : Family} (h : Joint b) (μ : Start) :
    Measurable (Function.uncurry (b μ)) := by
  unfold Joint at h
  exact h.comp (f := fun p => (μ,p)) (measurable_const.prodMk measurable_id)

theorem joint_heat : Joint HeatStart.evolve := by
  let S := {p : ℝ × ℝ | 0 < p.1}
  let f := fun p : S => fun μ : Start => HeatStart.evolve μ p.val.1 p.val.2
  have hf : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro μ
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (HeatStart.joint_continuous μ p.property p.val.2).comp (f := Subtype.val) continuousAt_subtypeVal
    · intro p
      have h : Measurable (fun y => heatKernel p.val.1 (p.val.2-y)) :=
        ((continuous_heatKernel p.property).comp (continuous_const.sub continuous_id)).measurable
      have hm : Measurable (fun μ : Start => (μ : Measure ℝ)) := measurable_subtypeVal
      have he := ((Measure.measurable_lintegral h.ennreal_ofReal).comp hm).ennreal_toReal
      convert he using 1
      funext μ
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => heatKernel_nonneg _ _)
        h.aestronglyMeasurable
  unfold Joint
  apply measurable_of_restrict_of_restrict_compl (s := {p : Start × ℝ × ℝ | 0 < p.2.1})
    (measurableSet_lt measurable_const measurable_snd.fst)
  · let R := {p : Start × ℝ × ℝ | 0 < p.2.1}
    let L : R → S := fun p => ⟨p.val.2,p.property⟩
    have hL : Measurable L := (measurable_subtypeVal.snd).subtype_mk
    have hh : Measurable (fun p : R => (L p, p.val.1)) := hL.prodMk measurable_subtypeVal.fst
    exact hf.comp hh
  · convert (measurable_const (a := (0 : ℝ))) using 1
    funext p
    have hn : ¬ 0 < p.val.2.1 := p.property
    simp [Set.domRestrict, HeatStart.evolve, heatKernel, hn]

theorem Joint.dampMeas {b : Family} (h : Joint b) (C : ℝ) :
    Joint (fun μ => damp C (b μ)) := by
  let g := fun p : ((Start × ℝ × ℝ) × ℝ) × ℝ =>
    heatKernel (p.1.1.2.1-p.1.2) (p.1.1.2.2-p.2) * b p.1.1.1 p.1.2 p.2
  have hg : Measurable g := by
    have hk : Measurable (fun p : ((Start × ℝ × ℝ) × ℝ) × ℝ =>
        heatKernel (p.1.1.2.1-p.1.2) (p.1.1.2.2-p.2)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
      fun_prop
    refine hk.mul ?_
    · unfold Joint at h
      exact h.comp (f := fun p : ((Start × ℝ × ℝ) × ℝ) × ℝ => (p.1.1.1,p.1.2,p.2)) (by fun_prop)
  have hi := (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let A := {p : (Start × ℝ × ℝ) × ℝ | p.2 ∈ Ioo 0 p.1.2.1}
  have hA : MeasurableSet A := (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.snd.fst)
  have hw : Measurable (fun p : (Start × ℝ × ℝ) × ℝ => Real.exp (-C*(p.1.2.1-p.2))) := by fun_prop
  have H := (((hw.mul hi).indicator hA).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  unfold Joint damp
  simp_rw [← integral_indicator measurableSet_Ioo]
  exact H

end Unified.Absorption
