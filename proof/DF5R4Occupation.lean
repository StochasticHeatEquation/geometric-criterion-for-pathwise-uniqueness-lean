import DF5R4Delay

/-! Fubini on the evaluation kernel. Each test can read the entire pair
at one delay. In particular it need not split into one-state tests. -/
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

abbrev Plane₂ := ℝ × ℝ
abbrev StateTest := Plane₂ × StatePair → ℝ

def flat (s : ℝ≥0) (f : StateTest) (z : TrackPair) (p : Plane₂) :=
  f (p,evalPair (s+p.1.toNNReal) z)
def pathOcc (s : ℝ≥0) (M : Measure Plane₂) (f : StateTest) (z : TrackPair) :=
  ∫ p, flat s f z p ∂M

variable {M : Measure Plane₂} [IsFiniteMeasure M] {f : StateTest} {C : ℝ}

theorem flat_meas (s : ℝ≥0) (mf : Measurable f) : Measurable (Function.uncurry (flat s f)) :=
  mf.comp (measurable_snd.prodMk (evalPair_joint.comp
    ((measurable_const.add (measurable_real_toNNReal.comp measurable_snd.fst)).prodMk measurable_fst)))

theorem pathOcc_meas (s : ℝ≥0) (mf : Measurable f) : Measurable (pathOcc s M f) :=
  ((flat_meas s mf).stronglyMeasurable.integral_prod_right' (ν:=M)).measurable

theorem flat_int (Q : Measure TrackPair) [IsFiniteMeasure Q] (s : ℝ≥0)
    (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ C) :
    Integrable (Function.uncurry (flat s f)) (Q.prod M) :=
  (integrable_const C).mono' (flat_meas s mf).aestronglyMeasurable (ae_of_all _ fun _ => bf _)

theorem equal_occupation {P Q : Measure TrackPair} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {s : ℝ≥0} (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ C)
    (h : ∀ t, P.map (evalPair (s+t)) = Q.map (evalPair t)) :
    (∫ z, pathOcc s M f z ∂P) = ∫ z, pathOcc 0 M f z ∂Q := by
  unfold pathOcc
  rw [integral_integral_swap (flat_int P s mf bf),integral_integral_swap (flat_int Q 0 mf bf)]
  apply integral_congr_ae
  filter_upwards with p
  let g : StatePair → ℝ := fun a => f (p,a)
  have mg : Measurable g := mf.comp (measurable_const.prodMk measurable_id)
  simp only [flat,zero_add]
  exact (integral_map (evalPair_meas _).aemeasurable mg.aestronglyMeasurable).symm.trans
    ((congrArg (fun N : Measure StatePair => ∫ a, g a ∂N) (h p.1.toNNReal)).trans
      (integral_map (evalPair_meas _).aemeasurable mg.aestronglyMeasurable))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}

theorem rational_occupation (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v)
    (s : ℝ≥0) (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ Q : Measure TrackPair, IsFiniteMeasure Q →
      (∀ q : ℚ, 0 < q → Q.map (evalPair (qtime q)) = lawAfter P F s X Y (qtime q) ω) →
      P[pathOcc s M f ∘ pairPaths μ ν X Y | F s] ω = ∫ z, pathOcc 0 M f z ∂Q := by
  have hm := Mark.see_meas (F.le s)
  have hz := pairs_meas px py
  haveI : IsProbabilityMeasure (P.map (pairPaths μ ν X Y)) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have int : Integrable (pathOcc s M f) (P.map (pairPaths μ ν X Y)) :=
    (flat_int (M:=M) (P.map (pairPaths μ ν X Y)) s mf bf).integral_prod_left
  have h := condExp_ae_eq_integral_condDistrib hm hz.aemeasurable
    (pathOcc_meas (M:=M) s mf).stronglyMeasurable
    ((integrable_map_measure (pathOcc_meas s mf).aestronglyMeasurable hz.aemeasurable).mp int)
  rw [Mark.view_comap] at h
  filter_upwards [positive_rational_to_real px py s,h] with ω law he
  intro Q hQ rat
  haveI : IsProbabilityMeasure (pathGiven P F s μ ν X Y ω) := by unfold pathGiven; infer_instance
  exact he.trans (equal_occupation (P:=pathGiven P F s μ ν X Y ω) (s:=s)
    mf bf (fun t => (law Q hQ rat t).symm))

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.flat_meas
#print axioms SHEUnified.Group11.Fibre.DF5.flat_meas
#check @SHEUnified.Group11.Fibre.DF5.pathOcc_meas
#print axioms SHEUnified.Group11.Fibre.DF5.pathOcc_meas
#check @SHEUnified.Group11.Fibre.DF5.flat_int
#print axioms SHEUnified.Group11.Fibre.DF5.flat_int
#check @SHEUnified.Group11.Fibre.DF5.equal_occupation
#print axioms SHEUnified.Group11.Fibre.DF5.equal_occupation
#check @SHEUnified.Group11.Fibre.DF5.rational_occupation
#print axioms SHEUnified.Group11.Fibre.DF5.rational_occupation
