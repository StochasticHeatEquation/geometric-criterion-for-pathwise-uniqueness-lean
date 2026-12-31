import FirstInputs
import Unified.Local18.Absorbing

/-! Align the original predictable field with the canonical continuous
terminal reader on the actual scaled slab, in the prescribed time-space-
sample a.e. order. No pathwise pointwise density identification is used. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
  SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem random_height_read_on_slab (path : Shift.RandomPaths P F α ξ X u)
    (fixedReg : ∀ T : ℝ≥0, 0 < T → ∀ᵐ w ∂P, X T w ∈ Shift.regularMeasures)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (k x : ℝ) :
    ∀ᵐ r ∂slabTime, ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ w ∂P,
      zoomHeight u h k s x w (r,y) =
        h^(-k) * (readProfile (X (s+h*r).toNNReal w) (x+Real.sqrt h*y) : ℝ) := by
  have he := (SHEClosed.Joint.left_iff_current (fun _ => path.adapted.measurable)
    path.cadlag).mp path.leftDensity
  have ht := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  have q : QuasiMeasurePreserving (fun r : ℝ => s+h*r) volume volume :=
    (measurePreserving_add_left volume s).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hh.ne')
  have ht' := q.ae ((ae_restrict_iff' measurableSet_Ioi).mp ht)
  unfold slabTime
  filter_upwards [ae_restrict_of_ae ht',ae_restrict_mem measurableSet_Icc] with r hr ri
  have tr : 0 < s+h*r := add_pos_of_pos_of_nonneg hs (mul_nonneg hh.le ri.1)
  let T := (s+h*r).toNNReal
  have cur : ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (u T w) := hr tr
  have reg := fixedReg T (Real.toNNReal_pos.mpr tr)
  have eq : ∀ᵐ w ∂P, Paths.densityMeasure (u T w) =
      Paths.densityMeasure (fun y => readProfile (X T w) y) := by
    filter_upwards [cur,reg] with w c rw
    exact c.symm.trans (Shift.recover_spec rw)
  have hu : Measurable (fun p : ℝ × Ω => u T p.2 p.1) := by
    have h0 := Measurable.mono path.predictable
      (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    exact h0.comp (show Measurable (fun p : ℝ × Ω => ((T,p.2),p.1)) by fun_prop)
  have hv' : Measurable (fun p : ℝ × Ω => readProfile (X T p.2) p.1) :=
    continuous_eval.measurable.comp ((Shift.measurable_recover.comp
      ((path.adapted.measurable (i := T)).comp measurable_snd)).prodMk measurable_fst)
  have sw := densitySwap (P := P) (v := fun y w => u T w y)
    (z := fun y w => readProfile (X T w) y) hu hv' eq
  have q' : QuasiMeasurePreserving (fun y : ℝ => x+Real.sqrt h*y) volume volume :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume (Real.sqrt_pos.mpr hh).ne')
  filter_upwards [q'.ae sw] with y hy
  filter_upwards [hy] with w hw
  change h^(-k) * (u T w (x+Real.sqrt h*y) : ℝ) = _
  rw [hw]

theorem random_height_read_on_slab_prod (path : Shift.RandomPaths P F α ξ X u)
    (fixedReg : ∀ T : ℝ≥0, 0 < T → ∀ᵐ w ∂P, X T w ∈ Shift.regularMeasures)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (k x : ℝ) :
    ∀ᵐ z ∂slab, ∀ᵐ w ∂P,
      zoomHeight u h k s x w z =
        h^(-k) * (readProfile (X (s+h*z.1).toNNReal w) (x+Real.sqrt h*z.2) : ℝ) := by
  obtain ⟨Y,my,cy,ey⟩ := SHEClosed.Conditional.cadlag_version P X
    (fun _ => path.adapted.measurable) path.cadlag
  let G (p : (ℝ × ℝ) × Ω) := h^(-k) *
    (readProfile (Y (s+h*p.1.1).toNNReal p.2) (x+Real.sqrt h*p.1.2) : ℝ)
  let U (p : (ℝ × ℝ) × Ω) := zoomHeight u h k s x p.2 p.1
  have hm : Measurable G := measurable_const.mul (profile_joint.comp
    (((measurePathJoint Y my cy).comp (show Measurable
      (fun p : (ℝ × ℝ) × Ω => (p.2,s+h*p.1.1)) by fun_prop)).prodMk
      (show Measurable (fun p : (ℝ × ℝ) × Ω => x+Real.sqrt h*p.1.2) by fun_prop)))
  have hu : Measurable U := (zoomHeightMeasurable path.predictable h k s x).comp measurable_swap
  have eq : ∀ᵐ r ∂slabTime, ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ w ∂P,
      U ((r,y),w) = G ((r,y),w) := by
    filter_upwards [random_height_read_on_slab path fixedReg hs hh k x] with r rr
    filter_upwards [rr] with y ry
    filter_upwards [ry,ey] with w hw ew
    exact hw.trans (by unfold G; rw [ew])
  have e : ∀ᵐ z ∂slab, ∀ᵐ w ∂P, U (z,w) = G (z,w) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr eq
    have ms := measurable_measure_prodMk_left (ν := P) (measurableSet_eq_fun hu hm).compl
    simp only [ae_iff]
    exact measurableSet_eq_fun ms (measurable_const (a := (0:ℝ≥0∞)))
  filter_upwards [e] with z ez
  filter_upwards [ez,ey] with w hw ew
  exact hw.trans (by unfold G; rw [ew])

end Unified.Local18
#print axioms Unified.Local18.random_height_read_on_slab

#print axioms Unified.Local18.random_height_read_on_slab_prod
