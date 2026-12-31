import Unified.Local16.CumMeas

/-! Backward iteration with a predictable nonnegative rate. The rate
may have infinite integral on paths killed by the terminal density. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} {s t : ℝ≥0} {B : Set Ω}
  {f : ℝ≥0 × Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ≥0∞}

theorem weight_test {U V g : Ω → ℝ≥0∞} (hu : Measurable U) (hv : Measurable V)
    (h : ∀ B : Set Ω, MeasurableSet[F s] B → (∫⁻ ω in B, U ω ∂P) ≤ ∫⁻ ω in B, V ω ∂P)
    (hg : Measurable[F s] g) (hb : MeasurableSet[F s] B) :
    (∫⁻ ω in B, U ω * g ω ∂P) ≤ ∫⁻ ω in B, V ω * g ω ∂P := by
  have hl : (P.withDensity U).trim (F.le s) ≤ (P.withDensity V).trim (F.le s) := by
    refine @Measure.le_iff Ω (F s) _ _ |>.mpr fun S hS => ?_
    rw [trim_measurableSet_eq _ hS,trim_measurableSet_eq _ hS,withDensity_apply _ (F.le _ _ hS),
      withDensity_apply _ (F.le _ _ hS)]
    exact h S hS
  have h' {Z : Ω → ℝ≥0∞} (hz : Measurable Z) :
      (∫⁻ ω in B, Z ω * g ω ∂P) =
        ∫⁻ ω, B.indicator g ω ∂(P.withDensity Z).trim (F.le s) := by
    rw [lintegral_trim _ (hg.indicator hb),lintegral_withDensity_eq_lintegral_mul _ hz
      ((hg.indicator hb).mono (F.le _) le_rfl),← lintegral_indicator (F.le _ _ hb)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [h' hu,h' hv]
  exact lintegral_mono' hl le_rfl

def back (f : ℝ≥0 × Ω → ℝ≥0∞) (t : ℝ≥0) : ℕ → ℝ≥0 × Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => fun p => 1 + ∫⁻ r in Ioc p.1 t, back f t n (r,p.2) * f (r,p.2) ∂timeMeasure

theorem back_meas (hf : Measurable f) (t : ℝ≥0) (n : ℕ) : Measurable (back f t n) := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let S := {z : (ℝ≥0 × Ω) × ℝ≥0 | z.1.1 < z.2 ∧ z.2 ≤ t}
    have hs : MeasurableSet S := (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ≥0 => back f t n (z.2,z.1.2) * f (z.2,z.1.2)) :=
      (ih.mul hf).comp (measurable_snd.prodMk measurable_fst.snd)
    convert (measurable_const (a := (1:ℝ≥0∞))).add
      ((hm.indicator hs).lintegral_prod_right' (ν := timeMeasure)) using 1
    funext p
    simp only [back,Pi.add_apply]
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl

def Dissipates (F : Filtration ℝ≥0 m) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ≥0∞)
    (f : ℝ≥0 × Ω → ℝ≥0∞) : Prop :=
  ∀ s t, s ≤ t → ∀ B : Set Ω, MeasurableSet[F s] B →
    (∫⁻ ω in B, W t ω ∂P) +
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * f (r,ω) ∂P ∂timeMeasure) ≤
        ∫⁻ ω in B, W s ω ∂P

theorem back_bound [IsFiniteMeasure P] (hw : ∀ r, Measurable (W r))
    (hf : Measurable[F.predictable] f) (hd : Dissipates F P W f) (n : ℕ)
    (hst : s ≤ t) (hb : MeasurableSet[F s] B) :
    (∫⁻ ω in B, W t ω * back f t n (s,ω) ∂P) ≤ ∫⁻ ω in B, W s ω ∂P := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hm := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  induction n generalizing s B with
  | zero =>
    simp only [back,mul_one]
    exact le_trans le_self_add (hd s t hst B hb)
  | succ n ih =>
    have hg := back_meas hm t n
    let G := fun r ω => W t ω * (back f t n (r,ω) * f (r,ω))
    have hG : Measurable (Function.uncurry G) := ((hw t).comp measurable_snd).mul (hg.mul hm)
    have he (ω) : W t ω * back f t (n+1) (s,ω) =
        W t ω + ∫⁻ r in Ioc s t, G r ω ∂timeMeasure := by
      have hv : Measurable (fun r => back f t n (r,ω) * f (r,ω)) :=
        (hg.mul hm).comp measurable_prodMk_right
      simp only [back,mul_add,mul_one,G]
      rw [lintegral_const_mul _ hv]
    simp_rw [he]
    rw [lintegral_add_left (hw t),← lintegral_lintegral_swap hG.aemeasurable]
    refine le_trans (add_le_add le_rfl (lintegral_mono_ae ?_)) (hd s t hst B hb)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := weight_test ((hw t).mul (hg.comp (measurable_prodMk_left (x := r)))) (hw r)
      (fun S hS => ih hr.2 hS) (rate_past hf r).1 (F.mono hr.1.le _ hb)
    simpa only [G,Pi.mul_apply,Function.comp_apply,mul_assoc] using h

end Unified.Local16
