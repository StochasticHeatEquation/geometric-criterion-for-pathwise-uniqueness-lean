import DS5Thermal
import DS5Fibre

/-! Transfer the weighted energy onto the specified time-space rectangle.
    The physical and normalized integration measures agree exactly there. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open ClockRoot HeatStart ShortInput05
namespace DS5.Physical
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u b : Paths.Field Ω}
  {a γ x D q L : ℝ} {δ t : ℝ≥0} {d : ClockRoot.Driver P F a} {c : Scheme a}
  {A : Restrict.Reader} {M : ℝ≥0∞} {J N : ℝ≥0 → Ω → Conv.Space}

open DS5.Box DS5.Moments DS5.Freeze
open SHEUnified.Group24.Boxed (crest crest_anti)

def embed : XY → ℝ × ℝ := Prod.map NNReal.toReal id
theorem embed_meas : Measurable embed :=
  (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd

theorem embed_le : area.map embed ≤ Clock.spaceTime 1 := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have mt : tv.map NNReal.toReal ≤ volume.restrict (Ioc (0:ℝ) 1) := by
    rw [tv,timeBox,← Measure.restrict_map measurable_coe_nnreal_real measurableSet_Icc,
      he.map_comap]
    refine Measure.restrict_mono ?_ Measure.restrict_le_self
    exact fun y hy => ⟨lt_of_lt_of_le (by norm_num) hy.1,le_trans hy.2 (by norm_num)⟩
  have hm := Measure.map_prod_map tv xv measurable_coe_nnreal_real (measurable_id (α:=ℝ))
  rw [Measure.map_id] at hm
  rw [area,embed,← hm,Clock.spaceTime,NNReal.coe_one]
  exact Measure.prod_mono mt Measure.restrict_le_self

def floorW := crest 2 * Real.exp (-1)
theorem floorW_pos : 0 < floorW := by unfold floorW crest; positivity

theorem floor_bound : ∀ᵐ p ∂area, floorW ≤ w 2 0 (embed p) := by
  filter_upwards [area_mem] with p hp
  have ht : 1 ≤ 2-(p.1:ℝ) := by linarith [hp.1.2]
  have ht' : 2-(p.1:ℝ) ≤ 2 := by linarith [hp.1.1]
  have pos := zero_lt_one.trans_le ht
  have hv := crest_anti pos ht'
  have hx : p.2^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp.2 2
  change floorW ≤ heatKernel (2-(p.1:ℝ)) (0-p.2)
  rw [heatKernel,if_pos pos]
  refine mul_le_mul hv (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (show 0 ≤ crest (2-(p.1:ℝ)) by unfold crest; positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hx,ht]

theorem square_area (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    (∫⁻ p, (ENNReal.ofReal (fld u (ω,p)))^2 ∂area) ≤
      (ENNReal.ofReal (floorW⁻¹))^2 * heatEnergy 2 0 u 1 ω := by
  let z := fun p => ENNReal.ofReal (w 2 0 p) * read u ω p
  have mz : Measurable z := (w_meas 2 0).ennreal_ofReal.mul
    ((ClockRoot.read_meas hu).comp (measurable_prodMk_left (x:=ω)))
  refine le_trans (b:=(ENNReal.ofReal (floorW⁻¹))^2 *
    ∫⁻ p, (z p)^2 ∂area.map embed) ?_ (mul_le_mul_right (lintegral_mono' embed_le le_rfl) _)
  rw [lintegral_map (mz.pow_const (2:ℕ)) embed_meas,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [floor_bound] with p hp
  rw [← mul_pow]
  apply pow_le_pow_left'
  change ENNReal.ofReal (fld u (ω,p)) ≤ ENNReal.ofReal (floorW⁻¹) *
    (ENNReal.ofReal (w 2 0 (embed p)) * (u ((p.1:ℝ).toNNReal) ω p.2 : ℝ≥0∞))
  rw [Real.toNNReal_coe,fld,ENNReal.ofReal_coe_nnreal,← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr floorW_pos.le)]
  apply le_mul_of_one_le_left'
  rw [ENNReal.one_le_ofReal]
  exact (one_le_inv_mul₀ floorW_pos).mpr hp

def upper (a γ q L : ℝ) :=
  ((ENNReal.ofReal (floorW⁻¹))^2)^(q/2) * bound a γ q L * (area univ)^(1-q/2)

theorem upper_fin (had : RootAux.Admissible a γ) (hq : 0 < q) (hq' : q < a) (L : ℝ) :
    upper a γ q L ≠ ∞ := by
  have h : 0 ≤ 1-q/2 := by linarith [had.upper]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (half_pos hq).le (by finiteness)) (bound_finite had hq L))
    (ENNReal.rpow_ne_top_of_nonneg h (measure_ne_top _ _))

theorem box_q (hu : Paths.PredictableField F.predictable u)
    (hq : 0 < q) (hq' : q ≤ 2) (ω : Ω) :
    (∫⁻ p, ENNReal.ofReal (fld u (ω,p)^q) ∂area) ≤
      ((ENNReal.ofReal (floorW⁻¹))^2)^(q/2) * heatEnergy 2 0 u 1 ω ^ (q/2) *
        (area univ)^(1-q/2) := by
  have hf := ((field_meas hu).comp (measurable_prodMk_left (x:=ω))).ennreal_ofReal
  have h := RootAux.product_powers area (hf.pow_const (2:ℕ)) (measurable_const (a:=(1:ℝ≥0∞)))
    (half_pos hq) (show 0 ≤ 1-q/2 by linarith) (by ring)
  rw [lintegral_const,one_mul] at h
  refine le_trans ?_ (h.trans (mul_le_mul_left
    ((ENNReal.rpow_le_rpow (square_area hu ω) (half_pos hq).le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (half_pos hq).le)) _))
  apply lintegral_mono
  intro p
  have hn : 0 ≤ fld u (ω,p) := NNReal.coe_nonneg _
  change ENNReal.ofReal (fld u (ω,p)^q) ≤
    ((ENNReal.ofReal (fld u (ω,p)))^2)^(q/2) * (1:ℝ≥0∞)^(1-q/2)
  rw [ENNReal.one_rpow,mul_one,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show ((2:ℕ):ℝ)*(q/2) = q by push_cast; ring,
    ENNReal.ofReal_rpow_of_nonneg hn hq.le]

#print axioms embed_le
#print axioms square_area
#print axioms box_q
end DS5.Physical
