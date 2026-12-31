import DF5R4Occupation
import DF5R4Current

/-! Double-field occupancy from only the positive-rational pair laws.
The restart space is universally quantified inside the full-measure event. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
local instance : PolishSpace (FiniteMeasure ℝ) := Stamp.state_polish

abbrev FieldTest := Plane₂ × (ℝ × ℝ) → ℝ

def fromState (f : FieldTest) (p : Plane₂ × StatePair) :=
  f (p.1,Resolve.value p.2.1 p.1.2,Resolve.value p.2.2 p.1.2)

theorem fromState_meas {f : FieldTest} (hf : Measurable f) : Measurable (fromState f) :=
  hf.comp (measurable_fst.prodMk
    ((Resolve.meas_value.comp (measurable_snd.fst.prodMk measurable_fst.snd)).prodMk
      (Resolve.meas_value.comp (measurable_snd.snd.prodMk measurable_fst.snd))))

def fieldOcc {Ω : Type*} (s : ℝ≥0) (M : Measure Plane₂)
    (f : FieldTest) (u v : Paths.Field Ω) (ω : Ω) :=
  ∫ p, f (p,(u (s+p.1.toNNReal) ω p.2 : ℝ),(v (s+p.1.toNNReal) ω p.2 : ℝ)) ∂M

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {M : Measure Plane₂} {f : FieldTest} {C : ℝ}

theorem read_both (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (s : ℝ≥0) (hM : M ≤ futurePlane) (f : FieldTest) :
    pathOcc s M (fromState f) ∘ pairPaths μ ν X Y =ᵐ[P] fieldOcc s M f u v := by
  filter_upwards [at_ae px.weakData py.weakData,read_current px s,read_current py s] with ω he hu hv
  apply integral_congr_ae
  filter_upwards [ae_mono hM hu,ae_mono hM hv] with p hu' hv'
  change fromState f (p,evalPair _ (pairPaths μ ν X Y ω)) = _
  rw [he]
  simp only [fromState,stateAt,hu',hv']

universe w
theorem rational_field_occ [IsFiniteMeasure M] (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α ν Y v) (s : ℝ≥0)
    (hM : M ≤ futurePlane) (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsComplete Q] [G.IsRightContinuous]
      {X' Y' : Paths.Process S} {u' v' : Paths.Field S},
      Paths.PathData Q G α (X s ω) X' u' → Paths.PathData Q G α (Y s ω) Y' v' →
      (∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) = lawAfter P F s X Y (qtime q) ω) →
      P[fieldOcc s M f u v | F s] ω = ∫ z, fieldOcc 0 M f u' v' z ∂Q := by
  have h := rational_occupation (M:=M) px.weakData py.weakData s
    (fromState_meas mf) (C:=C) (fun _ => bf _)
  have ce := condExp_congr_ae (m:=F s) (read_both px py s hM f)
  filter_upwards [h,ce] with ω law he
  intro S mS Q iQ G cg rg X' Y' u' v' px' py' rat
  let Z := pairPaths (X s ω) (Y s ω) X' Y'
  have hZ : Measurable Z := pairs_meas px'.weakData py'.weakData
  haveI : IsProbabilityMeasure (Q.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr iQ
  have ef := law (Q.map Z) inferInstance (fun q hq =>
    (laws_ae px'.weakData py'.weakData _).trans (rat q hq))
  rw [integral_map hZ.aemeasurable (pathOcc_meas _ (fromState_meas mf)).aestronglyMeasurable] at ef
  exact he.symm.trans (ef.trans (integral_congr_ae (read_both px' py' 0 hM f)))

theorem rectangle_le {A B : Set ℝ} (ha : A ⊆ Ioi 0) :
    (volume.restrict A).prod (volume.restrict B) ≤ futurePlane :=
  Measure.prod_mono (Measure.restrict_mono ha le_rfl) Measure.restrict_le_self

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.fromState_meas
#print axioms SHEUnified.Group11.Fibre.DF5.fromState_meas
#check @SHEUnified.Group11.Fibre.DF5.read_both
#print axioms SHEUnified.Group11.Fibre.DF5.read_both
#check @SHEUnified.Group11.Fibre.DF5.rational_field_occ
#print axioms SHEUnified.Group11.Fibre.DF5.rational_field_occ
#check @SHEUnified.Group11.Fibre.DF5.rectangle_le
#print axioms SHEUnified.Group11.Fibre.DF5.rectangle_le
