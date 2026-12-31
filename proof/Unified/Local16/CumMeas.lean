import Unified.Local16.ClockExpand
import Unified.Local16.Projection

/-! Joint and past measurability of a predictable clock primitive. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {f : ℝ≥0 × Ω → ℝ≥0∞}

def clockE (f : ℝ≥0 × Ω → ℝ≥0∞) (c : ℝ) (p : ℝ≥0 × Ω) :=
  ENNReal.ofReal (Real.exp (c * (cum (fun s => f (s,p.2)) p.1).toReal))

theorem cum_meas (hf : Measurable f) :
    Measurable (fun p : ℝ≥0 × Ω => cum (fun s => f (s,p.2)) p.1) := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let S := {p : (ℝ≥0 × Ω) × ℝ≥0 | 0 < p.2 ∧ p.2 ≤ p.1.1}
  have hs : MeasurableSet S := (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ≥0 => f (p.2,p.1.2)) :=
    hf.comp (measurable_snd.prodMk measurable_fst.snd)
  convert (hm.indicator hs).lintegral_prod_right' (ν := timeMeasure) using 1
  funext p
  rw [cum,← lintegral_indicator measurableSet_Ioc]
  rfl

theorem rate_past (hf : Measurable[F.predictable] f) (t : ℝ≥0) :
    Measurable[F t] (fun ω => f (t,ω)) ∧
    Measurable[F t] (fun ω => cum (fun s => f (s,ω)) t) := by
  let : MeasurableSpace Ω := F t
  let k (p : ℝ≥0 × Ω) : Iic t := ⟨min p.1 t,min_le_right p.1 t⟩
  have hk : Measurable k := (measurable_fst.min measurable_const).subtype_mk
  have h : Measurable (fun p : ℝ≥0 × Ω => f (min p.1 t,p.2)) :=
    hf.comp ((measurable_inclusion_predictable (𝓕 := F) (i := t)).comp (hk.prodMk measurable_snd))
  constructor
  · simpa only [Function.comp_def,min_self] using h.comp (measurable_prodMk_left (x := t))
  · convert (cum_meas h).comp (measurable_prodMk_left (x := t)) using 1
    funext ω
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg (fun r => f (r,ω)) (min_eq_left hs.2).symm

theorem clockE_meas (hf : Measurable[F.predictable] f) (c : ℝ) :
    Measurable (clockE f c) ∧ Adapted F (fun t ω => clockE f c (t,ω)) := by
  have hm : Measurable f := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  exact ⟨(measurable_const.mul (cum_meas hm).ennreal_toReal).exp.ennreal_ofReal,
    fun t => (measurable_const.mul (rate_past hf t).2.ennreal_toReal).exp.ennreal_ofReal⟩

end Unified.Local16
