import G19ScalePast
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

def AtLeastOne (M : Measure Point) : Prop :=
  ∀ C : Set Point, M C ≠ 0 → 1 ≤ M C

structure Paid (P : Measure Ω) (F : Filtration ℝ≥0 m) (a : Stable.Index)
    (M : Ω → Measure Point) : Prop where
  eval : ∀ C : Set Point, MeasurableSet C → Measurable (fun w => M w C)
  past : ∀ C : Set Point, MeasurableSet C → ∀ t, (∀ q ∈ C, q.1 ≤ t) →
    Measurable[F t] (fun w => M w C)
  mean : ∀ E : Set (Ω × Point), predSet F E →
    (∫⁻ w, M w (Prod.mk w ⁻¹' E) ∂P) = (P.prod (intensity a)) E
  unit : ∀ᵐ w ∂P, AtLeastOne (M w)

theorem raw_atomic (D : MarkedPRM a P F) : ∀ᵐ w ∂P, AtLeastOne (D.N w) := by
  filter_upwards [D.unit_atoms] with w hw C hc
  by_contra! h
  apply hc
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hw] with q hq hq'
  exact h.not_ge (hq.trans (measure_mono (singleton_subset_iff.mpr hq')))

theorem input_paid [F.IsComplete P] (D : MarkedPRM a P F) : Paid P F a D.N := by
  refine ⟨D.eval,?_,fun E h => (count_lift D h).2,raw_atomic D⟩
  intro C hC t ht
  have he (w : Ω) : Prod.mk w ⁻¹' (univ ×ˢ C) = C := by ext; simp
  have g := section_past D (window_pred hC) t (fun z hz => ht z.2 hz.2)
  simp_rw [he] at g
  exact g

theorem scaled_atomic (pr : PredictableField F r) (ps : PredictableField F s)
    (D B : MarkedPRM a P F) :
    ∀ᵐ w ∂P, ∀ C : Set Point, MeasurableSet C → scaledSum D B r s w C ≠ 0 →
      1 ≤ scaledSum D B r s w C := by
  filter_upwards [raw_atomic D,raw_atomic B] with w hd hb C hC
  rw [scaledSum,coalesced,Measure.restrict_apply hC,Measure.add_apply,
    Measure.map_apply (scale_meas pr w) (hC.inter live_meas),
    Measure.map_apply (scale_meas ps w) (hC.inter live_meas)]
  by_cases h : D.N w (scaleMark r w ⁻¹' (C ∩ live)) = 0
  · rw [h,zero_add]
    exact hb _
  exact fun _ => (hd _ h).trans le_self_add

theorem sum_paid [F.IsComplete P] (D B : MarkedPRM a P F) (un : UnitWeights F a.val r s) :
    Paid P F a (scaledSum D B r s) := by
  refine ⟨fun _ => scaled_meas D B un,fun _ => scaled_past D B un,
    fun _ h => (compensated_count D B un h).2,?_⟩
  filter_upwards [scaled_atomic un.1 un.2.1 D B] with w hw C
  rw [← measure_toMeasurable (μ:=scaledSum D B r s w) C]
  exact hw _ (measurableSet_toMeasurable _ _)

variable {M : Ω → Measure Point}
theorem Paid.mean_all (p : Paid P F a M) (C : Window a) :
    (∫⁻ w, M w C.carrier ∂P) = intensity a C.carrier := by
  have h := p.mean _ (window_pred C.measurable)
  have he (w : Ω) : Prod.mk w ⁻¹' (univ ×ˢ C.carrier) = C.carrier := by ext; simp
  simpa only [he,Measure.prod_prod,measure_univ,one_mul] using h

theorem Paid.finite (p : Paid P F a M) (C : Window a) :
    ∀ᵐ w ∂P, M w C.carrier ≠ ∞ :=
  (ae_lt_top (p.eval _ C.measurable) ((p.mean_all C).trans_ne C.finite)).mono
    fun _ h => h.ne

theorem Paid.int (p : Paid P F a M) (C : Window a) :
    Integrable (fun w => (M w).real C.carrier) P :=
  (integrable_toReal_iff (p.eval _ C.measurable).aemeasurable (p.finite C)).mpr
    ((p.mean_all C).trans_ne C.finite)

theorem Paid.full (p : Paid P F a M) (C : Window a) :
    (∫ w, (M w).real C.carrier ∂P) = (intensity a).real C.carrier := by
  simp only [measureReal_def]
  rw [integral_toReal (p.eval _ C.measurable).aemeasurable
    ((p.finite C).mono fun _ h => lt_top_iff_ne_top.mpr h),p.mean_all]

theorem Paid.after (p : Paid P F a M) (C : Window a) {t : ℝ≥0} {S : Set Ω}
    (hS : MeasurableSet[F t] S) (ht : ∀ q ∈ C.carrier, t < q.1) :
    (∫ w in S, (M w).real C.carrier ∂P) = P.real S * (intensity a).real C.carrier := by
  have ma : MeasurableSet S := F.le _ _ hS
  have h : predSet F (S ×ˢ C.carrier) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have k : MeasurableSet (Ioi t ×ˢ S) := measurableSet_predictable_Ioi_prod hS
    have e : {z : (ℝ≥0 × Ω) × ℝ × ℝ | (z.1.2,z.1.1,z.2) ∈ S ×ˢ C.carrier} =
        (Prod.fst ⁻¹' (Ioi t ×ˢ S)) ∩
        {z : (ℝ≥0 × Ω) × ℝ × ℝ | (z.1.2,z.1.1,z.2) ∈ univ ×ˢ C.carrier} := by
      ext z
      exact ⟨fun hz => ⟨⟨ht _ hz.2,hz.1⟩,trivial,hz.2⟩,fun hz => ⟨hz.1.2,hz.2.2⟩⟩
    unfold predSet
    rw [e]
    exact (measurable_fst k).inter (window_pred (F:=F) C.measurable)
  have eq (w : Ω) : M w (Prod.mk w ⁻¹' (S ×ˢ C.carrier)) =
      S.indicator (fun w => M w C.carrier) w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      congr 1
      ext; simp [hw]
    rw [indicator_of_notMem hw,show Prod.mk w ⁻¹' (S ×ˢ C.carrier) = ∅ by ext; simp [hw],measure_empty]
  have b := p.mean _ h
  simp_rw [eq] at b
  rw [lintegral_indicator ma,Measure.prod_prod] at b
  simp only [measureReal_def]
  rw [integral_toReal (p.eval _ C.measurable).aemeasurable
    (ae_restrict_of_ae ((p.finite C).mono fun _ h => lt_top_iff_ne_top.mpr h)),b,ENNReal.toReal_mul]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.AtLeastOne
#print axioms SHEUnified.Group19.Triangle.AtLeastOne
#check @SHEUnified.Group19.Triangle.Paid
#print axioms SHEUnified.Group19.Triangle.Paid
#check @SHEUnified.Group19.Triangle.raw_atomic
#print axioms SHEUnified.Group19.Triangle.raw_atomic
#check @SHEUnified.Group19.Triangle.input_paid
#print axioms SHEUnified.Group19.Triangle.input_paid
#check @SHEUnified.Group19.Triangle.scaled_atomic
#print axioms SHEUnified.Group19.Triangle.scaled_atomic
#check @SHEUnified.Group19.Triangle.sum_paid
#print axioms SHEUnified.Group19.Triangle.sum_paid
#check @SHEUnified.Group19.Triangle.Paid.mean_all
#print axioms SHEUnified.Group19.Triangle.Paid.mean_all
#check @SHEUnified.Group19.Triangle.Paid.finite
#print axioms SHEUnified.Group19.Triangle.Paid.finite
#check @SHEUnified.Group19.Triangle.Paid.int
#print axioms SHEUnified.Group19.Triangle.Paid.int
#check @SHEUnified.Group19.Triangle.Paid.full
#print axioms SHEUnified.Group19.Triangle.Paid.full
#check @SHEUnified.Group19.Triangle.Paid.after
#print axioms SHEUnified.Group19.Triangle.Paid.after

