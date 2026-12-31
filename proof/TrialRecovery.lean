import CostTests

/- The terminal measure can be recovered measurably from the same
coordinates that detect the price. The affine rescaling preserves the
domain on which the recovery is exact. -/
open MeasureTheory Set Filter Unified SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

theorem recoverTrial :
    ∃ out : (ℕ → ℝ) → FiniteMeasure ℝ, Measurable out ∧
      ∀ ν ∈ Shift.regularMeasures, out (trial ν) = ν := by
  let S := {u : C(ℝ,ℝ≥0) | Shift.recoveredProfile (Shift.assemble u) = u ∧
    Shift.assemble u ∈ Shift.regularMeasures}
  have mS : MeasurableSet S :=
    (measurableSet_eq_fun (Shift.measurable_recover.comp Shift.measurable_assemble)
      measurable_id).inter (Shift.measurable_assemble Shift.measurable_regularMeasures)
  have : StandardBorelSpace S := mS.standardBorel
  let A : S → FiniteMeasure ℝ := fun u => Shift.assemble u.val
  have mA : Measurable A := Shift.measurable_assemble.comp measurable_subtypeVal
  have emb : MeasurableEmbedding (trial ∘ A) := by
    apply (trialMeas.comp mA).measurableEmbedding
    intro u v h
    have e : A u = A v := trialInjective u.property.2 v.property.2 h
    exact Subtype.ext (u.property.1.symm.trans ((congrArg Shift.recoveredProfile e).trans v.property.1))
  refine ⟨Function.extend (trial ∘ A) A (fun _ => 0),emb.measurable_extend mA measurable_const,?_⟩
  intro ν hv
  let u : S := ⟨Shift.recoveredProfile ν,by
    change Shift.recoveredProfile (Shift.assemble _) = _ ∧ Shift.assemble _ ∈ _
    rw [Shift.assemble_recover hv]
    exact ⟨rfl,hv⟩⟩
  have e : A u = ν := Shift.assemble_recover hv
  rw [← e]
  exact emb.injective.extend_apply _ _ _

theorem affineVolume {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (volume : Measure ℝ).map (fun z => (z-x)/r) = ENNReal.ofReal r • volume := by
  let f := fun z : ℝ => z-x
  let g := fun z : ℝ => z*r⁻¹
  have eq : (fun z => (z-x)/r) = g ∘ f := by ext z; exact div_eq_mul_inv _ _
  rw [eq,← Measure.map_map (show Measurable g by unfold g; fun_prop)
    (show Measurable f by unfold f; fun_prop)]
  rw [show (volume : Measure ℝ).map f = volume from (measurePreserving_sub_right volume x).map_eq,
    Real.map_volume_mul_right (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem affineMapDensity {r : ℝ} (hr : 0 < r) (x : ℝ) {f : ℝ → ℝ≥0} (mf : Continuous f) :
    (Paths.densityMeasure f).map (fun z => (z-x)/r) =
      ENNReal.ofReal r • Paths.densityMeasure (fun z => f (z*r+x)) := by
  let g := fun z : ℝ => (z-x)/r
  have mg : Measurable g := by unfold g; fun_prop
  let H := fun z : ℝ => (f (z*r+x) : ℝ≥0∞)
  have mh : Measurable H := by unfold H; fun_prop
  have e : (Paths.densityMeasure f).map g = (volume.map g).withDensity H := by
    ext B hb
    rw [Measure.map_apply mg hb,Paths.densityMeasure,withDensity_apply _ (mg hb),
      withDensity_apply _ hb,← lintegral_indicator hb,lintegral_map (mh.indicator hb) mg,
      ← lintegral_indicator (mg hb)]
    apply lintegral_congr
    intro z
    by_cases h : g z ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ g ⁻¹' B from h)]
      simp [H,g,div_mul_cancel₀ _ hr.ne']
    rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ g ⁻¹' B from h)]
  exact e.trans (by rw [show (volume : Measure ℝ).map g = _ from affineVolume hr x,
    withDensity_smul_measure]; rfl)

theorem regularFocus {ν : FiniteMeasure ℝ} (h : ν ∈ Shift.regularMeasures)
    {s : ℝ} (hs : 0 < s) (k x : ℝ) : focus s k x ν ∈ Shift.regularMeasures := by
  obtain ⟨f,mf,e⟩ := h
  let r := Real.sqrt s
  have hr : 0 < r := by unfold r; positivity
  let b := s^(-k-1/2)
  let c := ENNReal.ofReal b * ENNReal.ofReal r
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let g := fun z : ℝ => f (z*r+x)
  have mg : Continuous g := by unfold g; fun_prop
  refine ⟨fun z => c.toNNReal * g z,continuous_const.mul mg,?_⟩
  change ENNReal.ofReal b • (ν : Measure ℝ).map (fun z => (z-x)/r) = _
  rw [e,affineMapDensity hr x mf,smul_smul]
  have e' : (fun z => ((c.toNNReal * g z : ℝ≥0) : ℝ≥0∞)) =
      c • (fun z => (g z : ℝ≥0∞)) := by
    ext z
    simp only [ENNReal.coe_mul,ENNReal.coe_toNNReal hc,Pi.smul_apply,smul_eq_mul]
  unfold Paths.densityMeasure
  rw [e',withDensity_smul c mg.measurable.coe_nnreal_ennreal]

end CriticalGeometry
