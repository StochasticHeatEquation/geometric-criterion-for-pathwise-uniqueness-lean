import Unified.Local16.BiasSegmentGlue

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology symmDiff
noncomputable section
namespace Unified.Local16
namespace BiasSegmentGlue
open Unified.DotTakeover
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {J l i : ℕ} {k c K e p C : ℝ}
    {A : ℝ≥0 → Ω → ℝ}

theorem osc_meas [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (hil : i < l) :
    Measurable[F (prefixTime J (l-1))] (segmentOscillation Y J k i l) := by
  rw [time_eq]
  have hr : Segment.v J l ≤ Segment.v J (l-1) := Segment.v_anti (by omega)
  have hb : Segment.v J (l-1) ≤ Segment.v J i := Segment.v_anti (by omega)
  have hM : Measurable[F (Segment.v J (l-1))] (fun w =>
      ENNReal.ofReal (Segment.numerator Y k J l i w)) :=
    (Segment.swing_meas (P:=P) ha hc hr hb).ennreal_ofReal
  have he : segmentOscillation Y J k i l =ᵐ[P] (fun w =>
      ENNReal.ofReal (Segment.numerator Y k J l i w)) := by
    filter_upwards [hc] with w hw
    exact oscillation_eq hil w hw
  intro S hS
  let E := (fun w => ENNReal.ofReal (Segment.numerator Y k J l i w)) ⁻¹' S
  let V := (segmentOscillation Y J k i l) ⁻¹' S
  have hEV : E =ᵐ[P] V := by
    filter_upwards [he] with w hw
    simp [E,V,hw]
  have hn : MeasurableSet[F (Segment.v J (l-1))] (E ∆ V) :=
    Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr hEV) _
  change MeasurableSet[F (Segment.v J (l-1))] V
  rw [← symmDiff_symmDiff_cancel_left E V]
  exact (hM hS).symmDiff hn

theorem factor_meas [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (hA : Adapted F A) :
    Measurable[F (prefixTime J (l-1))] (segmentFactor Y A J k c K l) := by
  have hr : Segment.v J l ≤ Segment.v J (l-1) := Segment.v_anti (by omega)
  have hD : Measurable[F (prefixTime J (l-1))] (clockIncrement A J l) := by
    have h := prefixTime_antitone J (Nat.sub_le l 1)
    exact (hA _).sub ((hA _).mono (F.mono h) le_rfl)
  unfold segmentFactor
  let : MeasurableSpace Ω := F (prefixTime J (l-1))
  refine measurable_const.max (Measurable.iSup fun i => ?_)
  have hb : Segment.v J (l-1) ≤ Segment.v J i := Segment.v_anti (by have := i.property.2; omega)
  have hB : Measurable (biasLowHeight Y J k i (prefixTime J l)) := by
    rw [time_eq]
    have hh : (Segment.v J l:ℝ) < 32*Segment.scale i + Segment.v J i := by
      linarith [Segment.scale_pos i,NNReal.coe_le_coe.mpr (hr.trans hb)]
    have eq : biasLowHeight Y J k i (Segment.v J l) = Segment.B Y k J i (Segment.v J l) := by
      funext w; exact height_eq hh w
    rw [eq]
    have hm := Segment.B_meas (m:=m) (k:=k) ha hb hr
    change Measurable[F (prefixTime J (l-1))] _
    rw [time_eq]
    exact hm
  have hN := osc_meas (m:=m) (k:=k) (J:=J) (P:=P) ha hc i.property.2
  exact hN.div (((measurable_const.add hB).mul measurable_const).mul
      ((measurable_const.add hD).pow_const _)).ennreal_ofReal

theorem moment_event (hR : Segment.Result Q F Y A k c p K C J l)
    (he : 0 < 4*e) (hp : 4*e < p)
    (hc : ∀ᵐ w ∂Q, IsCadlag (fun t => Y t w))
    (hA : ∀ᵐ w ∂Q, 0 ≤ clockIncrement A J l w)
    {G : Set Ω} (hG : MeasurableSet[F (prefixTime J l)] G) :
    (∫⁻ w in G, (segmentFactor Y A J k c K l w)^(4*e) ∂Q) ≤
       ENNReal.ofReal (Segment.price (Segment.unitCost C p) p (4*e)) * Q G := by
  have hG' : MeasurableSet[F (Segment.v J l)] G := by rw [← time_eq]; exact hG
  obtain ⟨hi,_⟩ := hR.moment e he hp
  have hle := hR.moment_event he hp hG'
  have hn : ∀ w, 0 ≤ Segment.fourth (Segment.factor Y A k c K J l) e w := fun _ => by
    unfold Segment.fourth
    positivity
  have hq : (∫⁻ w in G, (segmentFactor Y A J k c K l w)^(4*e) ∂Q) =
       ∫⁻ w in G, ENNReal.ofReal (Segment.fourth (Segment.factor Y A k c K J l) e w) ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hc,ae_restrict_of_ae hA] with w hca ha
    rw [factor_eq w hca ha, ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (Segment.one_le w)) he.le]
    congr 1
    unfold Segment.fourth
    rw [← Real.rpow_mul_natCast (zero_le_one.trans (Segment.one_le w))]
    norm_num [mul_comm]
  rw [hq,← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  have hcost : 0 ≤ Segment.price (Segment.unitCost C p) p (4*e) := by
    by_contra! hn'
    have h := hR.moment_event he hp (G:=univ) MeasurableSet.univ
    simp at h
    exact hn'.not_ge ((integral_nonneg hn).trans h)
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
    rw [ENNReal.ofReal_mul (measureReal_nonneg : 0 ≤ Q.real G),measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top Q G),mul_comm])

theorem fourth_input [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (hA : Adapted F A)
    (ac : Q ≪ P) (hm : ∀ᵐ w ∂Q, MonotoneOn (fun t => A t w) (Iic 2))
    (hR : ∀ l, 1 ≤ l → l ≤ J → Segment.Result Q F Y A k c p K C J l)
    (he : 0 < 4*e) (hp : 4*e < p) :
    SegmentFourthInput Q F Y A J k c K e (ENNReal.ofReal (Segment.price (Segment.unitCost C p) p (4*e))) := by
  refine ⟨fun l hl hj => factor_meas ha hc hA, fun l hl hj G hG => ?_⟩
  refine moment_event (hR l hl hj) he hp (hc.filter_mono ac.ae_le) ?_ hG
  filter_upwards [hm] with w hw
  apply sub_nonneg.mpr
  apply hw
  · exact (prefixTime_le_one J l).trans (by norm_num)
  · exact (prefixTime_le_one J (l-1)).trans (by norm_num)
  · exact prefixTime_antitone J (Nat.sub_le l 1)

#print axioms fourth_input
#print axioms osc_meas
#print axioms factor_meas
#print axioms moment_event
end BiasSegmentGlue
end Unified.Local16
