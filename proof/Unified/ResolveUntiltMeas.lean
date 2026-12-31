import Unified.ResolveUntiltFTC

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Resolve.Untilt

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j r : ℝ} {ξ : Ω → State} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {s t : ℝ≥0} {f : Probe}

theorem price_meas_aux (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ)
    {σ : ℝ≥0 → ℝ≥0} (hs : Measurable σ)
    (hu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u (σ p.1.1) p.1.2 p.2)) :
    Measurable (fun p : ℝ≥0 × Ω => price u a j f r (σ p.1) p.2) := by
  have hk : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (r-(σ p.1.1 : ℝ),p.2)) := by fun_prop
  have h1 := f.flow_cont.measurable.comp hk
  have h2 := (((h1.pow_const a).mul ((measurable_coe_nnreal_real.comp hu).pow_const j)).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))).measurable
  simp only [Function.comp_def,Pi.mul_apply,price] at *
  exact h2

theorem price_meas (hu : Paths.PredictableField F.predictable u) (a j : ℝ) (f : Probe) (r : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω => price u a j f r p.1 p.2) :=
  price_meas_aux u a j f r (σ:=id) measurable_id (Measurable.mono hu
    (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl)

theorem price_min (hu : Paths.PredictableField F.predictable u) (a j : ℝ)
    (f : Probe) (r : ℝ) (t : ℝ≥0) :
    @Measurable (ℝ≥0 × Ω) ℝ (MeasurableSpace.prod inferInstance (F t)) _ (fun p : ℝ≥0 × Ω => price u a j f r (min p.1 t) p.2) := by
  let : MeasurableSpace Ω := F t
  let c (p : ℝ≥0 × Ω) : Iic t := ⟨min p.1 t,min_le_right p.1 t⟩
  have hc : Measurable c := (measurable_fst.min measurable_const).subtype_mk
  have hx := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
    (hc.prodMk measurable_snd)
  have hh := Measurable.comp hu ((hx.comp measurable_fst).prodMk measurable_snd)
  exact price_meas_aux u a j f r (σ:=fun s => min s t) (measurable_id.min measurable_const) hh

theorem price_adapted (hu : Paths.PredictableField F.predictable u) (a j : ℝ)
    (f : Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable[F t] (price u a j f r t) := by
  have hmin := price_min hu a j f r t
  let : MeasurableSpace Ω := F t
  simpa [Function.comp_def] using hmin.comp
    ((measurable_const (a:=t)).prodMk (measurable_id (α:=Ω)))

theorem charge_adapted (hu : Paths.PredictableField F.predictable u) (a j : ℝ)
    (f : Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable[F t] (charge u a j f r t) := by
  have hmin := price_min hu a j f r t
  let : MeasurableSpace Ω := F t
  have hm := hmin.comp ((measurable_snd (α:=Ω) (β:=ℝ)).real_toNNReal.prodMk
    measurable_fst)
  convert (hm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) (t:ℝ)))).measurable using 1
  funext ω
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hxt := Real.toNNReal_le_iff_le_coe.mpr hx.2
  simp [min_eq_left hxt]

theorem charge_aux {b : ℝ≥0 × Ω → ℝ} (hb : Measurable b) :
    Measurable (fun p : ℝ × Ω => ∫ v in Ioc (0:ℝ) (p.1.toNNReal : ℝ), b (v.toNNReal,p.2)) := by
  let S := {p : (ℝ × Ω) × ℝ | p.2 ∈ Ioc (0:ℝ) (p.1.1.toNNReal : ℝ)}
  have hs : MeasurableSet S := (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp measurable_fst.fst.real_toNNReal))
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ => b (p.2.toNNReal,p.1.2)) :=
    hb.comp (measurable_snd.real_toNNReal.prodMk measurable_fst.snd)
  convert ((hm.indicator hs).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable using 1
  funext p
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  simp only [indicator,S,mem_ofPred_eq]

theorem charge_meas (hu : Paths.PredictableField F.predictable u) (a j : ℝ)
    (f : Probe) (r : ℝ) :
    Measurable (fun p : ℝ × Ω => charge u a j f r p.1.toNNReal p.2) :=
  charge_aux (price_meas hu a j f r)

omit [IsProbabilityMeasure P] in
theorem tilt_adapted (h : Shift.RandomPaths P F a ξ X u) (j : ℝ) (f : Probe) (r : ℝ) :
    Adapted F (tilt X u a j f r) := fun t =>
  ((f.flow (r-t)).measurable.comp (h.adapted t)).mul (charge_adapted h.predictable a j f r t).neg.exp

omit m in
theorem tilt_nonneg (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (f : Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ tilt X u a j f r t ω :=
  mul_nonneg ((f.flow _).positive _) (exp_pos _).le

omit m in
theorem tilt_bound (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (f : Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) : tilt X u a j f r t ω ≤ 1 := by
  have hc : 0 ≤ charge u a j f r t ω := integral_nonneg (fun _ => price_nonneg ..)
  exact (mul_le_of_le_one_right ((f.flow _).positive _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hc))).trans ((f.flow _).bound _)

theorem tilt_int (h : Shift.RandomPaths P F a ξ X u) (j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    Integrable (tilt X u a j f r t) P :=
  Integrable.of_bound (((tilt_adapted h j f r t).mono (F.le t) le_rfl).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (tilt_nonneg ..)]
      exact tilt_bound ..)

end Unified.Resolve.Untilt
