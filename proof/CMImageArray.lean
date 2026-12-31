import CMImageLaw
import CMMixAdapted
import Unified.Local16.StrongWhiteActual
import Unified.Local16.StrongLaw

/-! Pass from the full record to the actual B106 array. All translations
are deterministic Borel inverses. The cell can have irrational endpoints.
The arbitrary-cell coordinate is reconstructed by the existing L² closure
of rational rectangle evaluations, followed by a Borel factorization. -/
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

def box (i : Sheet .all) := (G23.JointLaw.cell i).rectangle (startQ i.val) (stopQ i.val)

def wire (w : NoiseRecord) : WhiteData := fun i => Real.sqrt 2 * w (box i)

theorem wire_meas : Measurable wire :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (box i)).const_mul _

def edit (B : NoiseSet) (a : WhiteData) : WhiteData :=
  fun i => a i + Real.sqrt 2 * ⟪ind (box i),unitCell B⟫

def undo (B : NoiseSet) (a : WhiteData) : WhiteData :=
  fun i => a i - Real.sqrt 2 * ⟪ind (box i),unitCell B⟫

theorem edit_meas (B : NoiseSet) : Measurable (edit B) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _

theorem undo_meas (B : NoiseSet) : Measurable (undo B) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).sub_const _

theorem edit_left (B : NoiseSet) : Function.LeftInverse (undo B) (edit B) :=
  fun a => funext fun i => add_sub_cancel_right _ _

theorem edit_right (B : NoiseSet) : Function.RightInverse (undo B) (edit B) :=
  fun a => funext fun i => sub_add_cancel _ _

theorem edit_value (B : NoiseSet) (a : WhiteData) (i : Sheet .all) :
    edit B a i = a i + Real.sqrt 2 *
      (volume.real ((box i).carrier ∩ B.carrier) / Real.sqrt (volume.real B.carrier)) := by
  rw [edit,cell_overlap]

theorem edit_wire (B : NoiseSet) :
    edit B ∘ wire = wire ∘ translate (unitCell B) := by
  funext w i
  exact (mul_add _ _ _).symm

theorem edit_input (B : NoiseSet) (ω : Ω) :
    edit B (whiteRecord W ω) = fun i =>
      Real.sqrt 2 * translatedCode W B ω (i.val.1.1,i.val.1.2,i.val.2.1,i.val.2.2) := by
  funext i
  rw [edit_value]
  exact (mul_add _ _ _).symm

theorem wire_law : (P.map (totalWhite W)).map wire = P.map (whiteRecord W) :=
  Measure.map_map wire_meas (total_meas W)

theorem wire_ae {p : NoiseRecord → Prop} (hm : MeasurableSet {w | p w})
    (hp : ∀ᵐ ω ∂P, p (totalWhite W ω)) :
    ∀ᵐ w ∂P.map (totalWhite W), p w :=
  (ae_map_iff (total_meas W).aemeasurable hm).mpr hp

theorem read_unit (B : NoiseSet) :
    ∃ Z : WhiteData → ℝ, Measurable Z ∧
      ∀ᵐ w ∂P.map (totalWhite W), Z (wire w) = unitCoord B w := by
  obtain ⟨g,hg,he⟩ := Strong.white_read W
  have hv := Couple.whiteCode_value W B
  obtain ⟨k,hk,ek⟩ := hv.stronglyMeasurable_mk.exists_eq_measurable_comp
  let Z := fun a => k (g a) / Real.sqrt (volume.real B.carrier)
  have hm : Measurable Z := (hk.measurable.comp hg).div_const _
  refine ⟨Z,hm,wire_ae W (measurableSet_eq_fun (hm.comp wire_meas) (unit_meas B)) ?_⟩
  filter_upwards [he,hv.ae_eq_mk.trans (EventuallyEq.of_eq ek)] with ω h h'
  change k (g (whiteRecord W ω)) / _ = W.value B ω / _
  rw [h',Function.comp_apply,h] <;> rfl

theorem edit_law (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {Z : WhiteData → ℝ} (hm : Measurable Z)
    (hz : ∀ᵐ w ∂P.map (totalWhite W), Z (wire w) = unitCoord B w) :
    (P.map (whiteRecord W)).map (edit B) =
      (P.map (whiteRecord W)).withDensity (tilt ∘ Z) := by
  rw [← wire_law W,Measure.map_map (edit_meas B) wire_meas,edit_wire,
    ← Measure.map_map wire_meas (measurable_translate _),record_image W B hB]
  exact push_density wire_meas (tilt_meas.comp hm)
    (hz.mono fun w hw => congrArg tilt hw.symm)

theorem edit_unit (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {Z : WhiteData → ℝ} (hm : Measurable Z)
    (hz : ∀ᵐ w ∂P.map (totalWhite W), Z (wire w) = unitCoord B w) :
    ∀ᵐ a ∂P.map (whiteRecord W), Z (edit B a) = Z a + 1 := by
  rw [← wire_law W]
  apply (ae_map_iff wire_meas.aemeasurable
    (measurableSet_eq_fun (hm.comp (edit_meas B)) (hm.add_const 1))).mpr
  filter_upwards [hz,(record_CM W (unitCell B)).ae hz] with w h h'
  have e := congrFun (edit_wire B) w
  change edit B (wire w) = wire (translate (unitCell B) w) at e
  change Z (edit B (wire w)) = Z (wire w) + 1
  rw [e,h',h,unit_add B hB]

theorem edit_qmp (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
    QuasiMeasurePreserving (edit B) (P.map (whiteRecord W)) (P.map (whiteRecord W)) := by
  obtain ⟨Z,hm,hz⟩ := read_unit W B
  refine ⟨(edit_meas B).aemeasurable,?_⟩
  rw [edit_law W B hB hm hz]
  exact withDensity_absolutelyContinuous _ _

theorem edit_future (B : NoiseSet) (t : ℝ≥0) (hb : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ))
    {g : WhiteData → WhiteData} (mg : Measurable g)
    (hg : Strong.futureWhite W t =ᵐ[P] g ∘ whiteRecord W) :
    ∀ᵐ a ∂P.map (whiteRecord W), g (edit B a) = g a := by
  let A := fun i : Sheet .all =>
    (G23.JointLaw.cell i).rectangle (t + startQ i.val) (t + stopQ i.val)
  let R : NoiseRecord → WhiteData := fun w i => Real.sqrt 2 * w (A i)
  have mr : Measurable R := measurable_pi_iff.mpr fun i => (measurable_pi_apply (A i)).const_mul _
  have he : ∀ᵐ w ∂P.map (totalWhite W), R w = g (wire w) :=
    wire_ae W (measurableSet_eq_fun mr (mg.comp wire_meas)) hg
  rw [← wire_law W]
  apply (ae_map_iff wire_meas.aemeasurable
    (measurableSet_eq_fun (mg.comp (edit_meas B)) mg)).mpr
  filter_upwards [he,(record_CM W (unitCell B)).ae he] with w h h'
  change g (edit B (wire w)) = g (wire w)
  rw [show edit B (wire w) = wire (translate (unitCell B) w) from congrFun (edit_wire B) w,
    ← h',← h]
  funext i
  have hx : (A i).carrier ∩ B.carrier = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have ht : (t:ℝ) ≤ ((t + startQ i.val:ℝ≥0):ℝ) := by simp
    exact (ht.trans_lt hp.1.1.1).not_ge (hb p hp.2)
  simp only [R,translate,cell_overlap,hx,measureReal_empty,zero_div,add_zero]

end DotCM.Mix
#check @DotCM.Mix.wire_meas
#print axioms DotCM.Mix.wire_meas
#check @DotCM.Mix.edit_meas
#print axioms DotCM.Mix.edit_meas
#check @DotCM.Mix.undo_meas
#print axioms DotCM.Mix.undo_meas
#check @DotCM.Mix.edit_left
#print axioms DotCM.Mix.edit_left
#check @DotCM.Mix.edit_right
#print axioms DotCM.Mix.edit_right
#check @DotCM.Mix.edit_value
#print axioms DotCM.Mix.edit_value
#check @DotCM.Mix.edit_wire
#print axioms DotCM.Mix.edit_wire
#check @DotCM.Mix.edit_input
#print axioms DotCM.Mix.edit_input
#check @DotCM.Mix.wire_law
#print axioms DotCM.Mix.wire_law
#check @DotCM.Mix.wire_ae
#print axioms DotCM.Mix.wire_ae
#check @DotCM.Mix.read_unit
#print axioms DotCM.Mix.read_unit
#check @DotCM.Mix.edit_law
#print axioms DotCM.Mix.edit_law
#check @DotCM.Mix.edit_unit
#print axioms DotCM.Mix.edit_unit
#check @DotCM.Mix.edit_qmp
#print axioms DotCM.Mix.edit_qmp
#check @DotCM.Mix.edit_future
#print axioms DotCM.Mix.edit_future
