import L14Increment.Driver

/-! Apply a different rearrangement at each space-time point,
chosen predictably. Only the actual finite activity box is touched. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {s M : ℝ} {T : ℝ≥0} {L : ℝ} {p : ℝ≥0 → Ω → ℝ → ℝ}

def cell (a : Index) (s M L p : ℝ) (T t : ℝ≥0) (y z : ℝ) :=
  if t ≤ T ∧ |y| ≤ L then relabel a s M p z else z

def transform (a : Index) (s M L : ℝ) (T : ℝ≥0) (p : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (z : Point) : Point :=
  (z.1,z.2.1,cell a s M L (p z.1 ω z.2.1) T z.1 z.2.1 z.2.2)

theorem cell_meas {E : Type*} [MeasurableSpace E] {v y z : E → ℝ} {t : E → ℝ≥0}
    (a : Index) (s M L : ℝ) (T : ℝ≥0)
    (hv : Measurable v) (ht : Measurable t) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun e => cell a s M L (v e) T (t e) (y e) (z e)) :=
  Measurable.ite ((measurableSet_le ht measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp hy) measurable_const)) (relabel_meas _ _ _ hv hz) hz

theorem transform_meas (a : Index) (s M L : ℝ) (T : ℝ≥0)
    (hp : PredictableField F p) (ω : Ω) : Measurable (transform a s M L T p ω) := by
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => p z.1.1 z.1.2 z.2) :=
    Measurable.mono hp (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk
    (cell_meas a s M L T (h.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd.fst)) measurable_fst measurable_snd.fst measurable_snd.snd))

theorem transform_pred (a : Index) (s M L : ℝ) (T : ℝ≥0) (hp : PredictableField F p)
    (g : Point → ℝ) (hg : Measurable g) :
    MarkedPredictable F (fun z => g (transform a s M L T p z.1 z.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => p z.1.1 z.1.2 z.2) := hp
  have time : Measurable (fun z : ℝ≥0 × Ω => z.1) := by
    apply measurable_of_Ioi
    intro x
    simpa [Set.prod_univ] using
      (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := x) MeasurableSet.univ)
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.1.1) := time.comp measurable_fst
  exact hg.comp (ht.prodMk (measurable_snd.fst.prodMk
    (cell_meas a s M L T (hm.comp (measurable_fst.prodMk measurable_snd.fst))
      ht measurable_snd.fst measurable_snd.snd)))

theorem transform_preserve (a : Index) (hs : 0 < s) (sm : s ≤ M) (L : ℝ) (T : ℝ≥0)
    (hp : PredictableField F p) (ω : Ω) :
    MeasurePreserving (transform a s M L T p ω) (intensity a) (intensity a) := by
  have hm := transform_meas a s M L T hp ω
  refine ⟨hm,?_⟩
  ext U hU
  rw [Measure.map_apply hm hU,intensity,Measure.prod_apply (hm hU),Measure.prod_apply hU]
  apply lintegral_congr
  intro t
  rw [Measure.prod_apply (measurable_prodMk_left (hm hU)),
    Measure.prod_apply (measurable_prodMk_left hU)]
  apply lintegral_congr
  intro y
  have h : MeasurePreserving (cell a s M L (p t ω y) T t y) (marks a) (marks a) := by
    by_cases b : t ≤ T ∧ |y| ≤ L
    · simpa only [show cell a s M L (p t ω y) T t y = relabel a s M (p t ω y)
        from funext fun _ => ite_eq_left b] using relabel_full a hs sm (p t ω y)
    rw [show cell a s M L (p t ω y) T t y = id from funext fun _ => ite_eq_right b]
    exact MeasurePreserving.id _
  exact h.measure_preimage (s:=Prod.mk y ⁻¹' (Prod.mk t ⁻¹' U))
    (measurable_prodMk_left (measurable_prodMk_left hU)).nullMeasurableSet

def activeWindow (a : Index) (hs : 0 < s) (M L : ℝ) (T : ℝ≥0) : Window a where
  carrier := Iic T ×ˢ Icc (-L) L ×ˢ Icc s M
  measurable := measurableSet_Iic.prod (measurableSet_Icc.prod measurableSet_Icc)
  finite := by
    have ht : (volume : Measure ℝ).comap NNReal.toReal (Iic T) < ∞ := by
      refine (Measure.comap_apply_le _ _ measurableSet_Iic.nullMeasurableSet).trans_lt ?_
      refine lt_of_le_of_lt (measure_mono (t:=Icc (0:ℝ) T) ?_) (by rw [Real.volume_Icc]; finiteness)
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨t.coe_nonneg,NNReal.coe_le_coe.mpr ht⟩
    have hz : marks a (Icc s M) < ∞ := by
      refine lt_of_le_of_lt (measure_mono (t:=Ioi (s/2)) (fun _ h =>
        (half_lt_self hs).trans_le h.1)) ?_
      rw [marks_above a (half_pos hs)]
      exact ENNReal.ofReal_lt_top
    rw [intensity_rectangle,Real.volume_Icc]
    exact (ENNReal.mul_lt_top ht (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)).ne

def adaptive (a : Index) (hs : 0 < s) (sm : s ≤ M) (L : ℝ) (T : ℝ≥0)
    (hp : PredictableField F p) : Shuffle a F where
  f := transform a s M L T p
  time _ _ := rfl
  law := transform_preserve a hs sm L T hp
  pred := transform_pred a s M L T hp
  outside := by
    refine ⟨activeWindow a hs M L T,?_⟩
    rintro ω ⟨t,y,z⟩ hz
    change (t,y,cell a s M L (p t ω y) T t y z) = (t,y,z)
    unfold cell
    split
    · rename_i h
      rw [relabel,ite_eq_right (fun e => hz ⟨h.1,abs_le.mp h.2,e⟩)]
    rfl

def adaptiveDriver [F.IsComplete P] (D : MarkedPRM a P F) (hs : 0 < s)
    (sm : s ≤ M) (L : ℝ) (T : ℝ≥0) (hp : PredictableField F p) : MarkedPRM a P F :=
  (adaptive a hs sm L T hp).driver D

theorem adaptive_eval [F.IsComplete P] (D : MarkedPRM a P F) (hs : 0 < s)
    (sm : s ≤ M) (L : ℝ) (T : ℝ≥0) (hp : PredictableField F p)
    (ω : Ω) {U : Set Point} (hU : MeasurableSet U) :
    (adaptiveDriver D hs sm L T hp).N ω U =
      D.N ω (transform a s M L T p ω ⁻¹' U) :=
  (adaptive a hs sm L T hp).driver_eval D ω hU

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.transform_preserve
#print axioms SHEUnified.L14Increment.transform_pred
#print axioms SHEUnified.L14Increment.adaptive
#print axioms SHEUnified.L14Increment.adaptiveDriver
#print axioms SHEUnified.L14Increment.adaptive_eval
