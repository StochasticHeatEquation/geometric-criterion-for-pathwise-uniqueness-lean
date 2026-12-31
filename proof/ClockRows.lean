import MarkedCost

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

local instance : SigmaFinite clockMeasure :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

abbrev Base (Ω : Type*) := (Ω × ℝ≥0) × ℝ

def reindex (z : Base Ω) : ℝ × Ω × ℝ := (z.1.2, z.1.1, z.2)
def time (z : Base Ω) : ℝ := z.1.2

theorem time_meas : Measurable (time (Ω := Ω)) :=
  measurable_coe_nnreal_real.comp measurable_fst.snd

theorem reindex_meas : Measurable (reindex (Ω := Ω)) :=
  time_meas.prodMk (measurable_fst.fst.prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
theorem base_integral [SFinite P] (g : ℝ × Ω × ℝ → ℝ)
    (hz : ∀ z, z.1 < 0 → g z = 0) :
    (∫ z, g (reindex z) ∂baseMeasure P) = ∫ z, g z ∂planeNoise P := by
  let e := (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.prodAssoc (α := ℝ≥0) (β := Ω) (γ := ℝ))
  have he : MeasurePreserving e (baseMeasure P) (clockMeasure.prod (P.prod volume)) :=
    (measurePreserving_prodAssoc clockMeasure P volume).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := clockMeasure)).prod
        (MeasurePreserving.id (volume : Measure ℝ)))
  let c : ℝ≥0 → ℝ := NNReal.toReal
  have hc : MeasurableEmbedding c := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmc : MeasurePreserving c clockMeasure (volume.restrict (Set.Ici 0)) := by
    refine ⟨hc.measurable,?_⟩
    unfold clockMeasure c
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe]
  let r := Prod.map c (id : Ω × ℝ → Ω × ℝ)
  have hr : MeasurePreserving r (clockMeasure.prod (P.prod volume))
      ((volume.restrict (Set.Ici 0)).prod (P.prod volume)) :=
    hmc.prod (MeasurePreserving.id _)
  have hme : MeasurableEmbedding r := hc.prodMap MeasurableEmbedding.id
  calc
    _ = (∫ z, g (r z) ∂clockMeasure.prod (P.prod volume)) :=
      he.integral_comp' (fun z => g (r z))
    _ = (∫ z, g z ∂(volume.restrict (Set.Ici 0)).prod (P.prod volume)) :=
      hr.integral_comp hme g
    _ = ∫ z, g z ∂planeNoise P := by
      rw [← Measure.restrict_univ (μ := P.prod (volume : Measure ℝ)), Measure.prod_restrict,
        ← integral_indicator (measurableSet_Ici.prod MeasurableSet.univ)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases h : 0 ≤ z.1
      · simp [Set.indicator,h]
      · simp [Set.indicator,h,hz z (lt_of_not_ge h)]

theorem basic_meas (h : PredictableField F f) : Measurable (plain f) := by
  have he : plain f = zeroExtendField f ∘ reindex := by
    ext z
    simp [plain, reindex, zeroExtendField]
  rw [he]
  exact h.measurable_zeroExtend.comp reindex_meas

theorem L2_transfer (p : PredictableField F f) (i : MemLp (zeroExtendField f) 2 (planeNoise P)) :
    MemLp (plain f) 2 (baseMeasure P) := by
  let e := (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.prodAssoc (α := ℝ≥0) (β := Ω) (γ := ℝ))
  have he : MeasurePreserving e (baseMeasure P) (clockMeasure.prod (P.prod volume)) :=
    (measurePreserving_prodAssoc clockMeasure P volume).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := clockMeasure)).prod
        (MeasurePreserving.id (volume : Measure ℝ)))
  have hmc : MeasurePreserving NNReal.toReal clockMeasure (volume.restrict (Set.Ici 0)) := by
    refine ⟨measurable_coe_nnreal_real,?_⟩
    unfold clockMeasure
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe]
  have hm : MeasurePreserving (reindex (Ω := Ω)) (baseMeasure P)
      ((volume.restrict (Set.Ici 0)).prod (P.prod volume)) :=
    (hmc.prod (MeasurePreserving.id _)).comp he
  exact ((i.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).comp_measurePreserving hm).ae_eq
    (ae_of_all _ fun z => by simp [Function.comp,reindex,zeroExtendField,plain])

theorem base_energy (P : Measure Ω) [IsProbabilityMeasure P] (η : ℝ)
    (f : ℝ≥0 → Ω → ℝ → ℝ) :
    (∫ z, weight η (time z) * plain f z ^ 2 ∂baseMeasure P) =
      energy P η (zeroExtendField f) := by
  unfold energy
  rw [← base_integral]
  · simp [time,reindex,zeroExtendField,plain]
  · intro z hz
    simp [zeroExtendField,not_le.mpr hz]


end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.base_integral
#print axioms Unified.Theory12.DC30.base_integral
#check Unified.Theory12.DC30.basic_meas
#print axioms Unified.Theory12.DC30.basic_meas
#check Unified.Theory12.DC30.L2_transfer
#print axioms Unified.Theory12.DC30.L2_transfer
#check Unified.Theory12.DC30.base_energy
#print axioms Unified.Theory12.DC30.base_energy
