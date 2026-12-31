import CMImagePast

/-! Commutation of the physical edit and the restart array. The cut need
not be rational. The translation of time changes neither the overlap
nor the unit normalization. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

def forward (s : ℝ≥0) (z : Plane) : Plane := ((s:ℝ),0) + z

theorem forward_mp (s : ℝ≥0) : MeasurePreserving (forward s) volume volume :=
  measurePreserving_add_left (volume : Measure Plane) ((s:ℝ),0)

def atCut (B : NoiseSet) {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) : NoiseSet where
  carrier := forward s ⁻¹' B.carrier
  measurable := (forward_mp s).measurable B.measurable
  nonnegTime p hp := by
    have h : (s:ℝ) < (s:ℝ) + p.1 := hs (forward s p) hp
    linarith
  finiteVolume := by
    rw [(forward_mp s).measure_preimage B.measurable.nullMeasurableSet]
    exact B.finiteVolume

theorem cut_vol (B : NoiseSet) {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) :
    volume.real (atCut B hs).carrier = volume.real B.carrier :=
  congrArg ENNReal.toReal ((forward_mp s).measure_preimage B.measurable.nullMeasurableSet)

def laterBox (s : ℝ≥0) (i : Sheet .all) :=
  (G23.JointLaw.cell i).rectangle (s + startQ i.val) (s + stopQ i.val)

theorem cut_box (s : ℝ≥0) (i : Sheet .all) :
    forward s ⁻¹' (laterBox s i).carrier = (box i).carrier := by
  ext p
  simp [forward,laterBox,box,SpatialCell.rectangle]

theorem cut_inner (B : NoiseSet) {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1)
    (i : Sheet .all) :
    ⟪ind (laterBox s i),unitCell B⟫ = ⟪ind (box i),unitCell (atCut B hs)⟫ := by
  rw [cell_overlap,cell_overlap,cut_vol B hs]
  have h := (forward_mp s).measure_preimage
    ((laterBox s i).measurable.inter B.measurable).nullMeasurableSet
  rw [preimage_inter,cut_box s i] at h
  exact congrArg (fun x => x.toReal / Real.sqrt (volume.real B.carrier)) h.symm

theorem edit_at_cut (B : NoiseSet) {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1)
    {g : WhiteData → WhiteData} (mg : Measurable g)
    (hg : Strong.futureWhite W s =ᵐ[P] g ∘ whiteRecord W) :
    ∀ᵐ a ∂P.map (whiteRecord W), g (edit B a) = edit (atCut B hs) (g a) := by
  let R : NoiseRecord → WhiteData := fun w i => Real.sqrt 2 * w (laterBox s i)
  have mr : Measurable R :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (laterBox s i)).const_mul _
  have he : ∀ᵐ w ∂P.map (totalWhite W), R w = g (wire w) :=
    wire_ae W (measurableSet_eq_fun mr (mg.comp wire_meas)) hg
  rw [← wire_law W]
  apply (ae_map_iff wire_meas.aemeasurable
    (measurableSet_eq_fun (mg.comp (edit_meas B)) ((edit_meas (atCut B hs)).comp mg))).mpr
  filter_upwards [he,(record_CM W (unitCell B)).ae he] with z h h'
  change g (edit B (wire z)) = edit (atCut B hs) (g (wire z))
  rw [show edit B (wire z) = wire (translate (unitCell B) z) from congrFun (edit_wire B) z,
    ← h',← h]
  funext i
  simp only [R,translate,edit,cut_inner B hs,mul_add]

end DotCM.Mix
#check @DotCM.Mix.forward_mp
#print axioms DotCM.Mix.forward_mp
#check @DotCM.Mix.cut_vol
#print axioms DotCM.Mix.cut_vol
#check @DotCM.Mix.cut_box
#print axioms DotCM.Mix.cut_box
#check @DotCM.Mix.cut_inner
#print axioms DotCM.Mix.cut_inner
#check @DotCM.Mix.edit_at_cut
#print axioms DotCM.Mix.edit_at_cut
