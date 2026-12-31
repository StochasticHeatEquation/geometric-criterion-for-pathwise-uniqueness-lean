import Unified.DotTakeover.G04SlabR13
open MeasureTheory Set Filter Unified SheTheorem Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.ArcTest

def leftMass (X : ℝ≥0 → Iterate.Space) (x : ℝ) :=
  mass (Function.leftLim X x.toNNReal)

def Piece (W : Iterate.Family) (μ : Iterate.Space) (X : ℝ≥0 → Iterate.Space) (r s : ℝ≥0) :=
  ∀ t ∈ Ico r s, X t = flow W μ (t-r)

variable {c α L y z : ℝ} {μ ν : Iterate.Space} {W : Iterate.Family}
    {A : Set ℝ} {r s t T R : ℝ≥0} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {τ : WithTop ℝ≥0} {l : List Hit}

theorem piece_cont (hw : GlobalLaw α c W) (μ : Iterate.Space) (r : ℝ≥0) :
    Continuous (fun t => flow W μ (t-r)) :=
  (flow_cont hw μ).comp (continuous_id.sub continuous_const)

theorem piece_right (hw : GlobalLaw α c W) (h : Piece W μ X r s) (ht : t ∈ Ico r s) :
    ContinuousWithinAt X (Ioi t) t := by
  rw [ContinuousWithinAt,h t ht]
  apply ((piece_cont hw μ r).tendsto t).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with a ha has
  exact (h a ⟨ht.1.trans (le_of_lt ha),has⟩).symm

theorem piece_left (hw : GlobalLaw α c W) (h : Piece W μ X r s) (ht : t ∈ Ioc r s) :
    Tendsto X (𝓝[<] t) (𝓝 (flow W μ (t-r))) := by
  apply ((piece_cont hw μ r).tendsto t).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with a ha hra
  exact (h a ⟨le_of_lt hra,lt_of_lt_of_le ha ht.2⟩).symm

theorem left_eq (hw : GlobalLaw α c W) (h : Piece W μ X r s) (ht : t ∈ Ioc r s) :
    Function.leftLim X t = flow W μ (t-r) := by
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨r,ht.1⟩
  exact leftLim_eq_of_tendsto (piece_left hw h ht)

theorem piece_density (hw : GlobalLaw α c W) (h : Piece W μ X r s) (hu : Segment W μ u r s)
    (ht : t ∈ Ioc r s) :
    (Function.leftLim X t).toMeasure = Paths.densityMeasure (u t) := by
  rw [left_eq hw h ht,flow_density hw μ (tsub_pos_of_lt ht.1),NNReal.coe_sub ht.1.le,
    show u t = _ from funext (hu t ht)]

theorem piece_mass (hw : GlobalLaw α c W) (h : Piece W μ X r s) (hu : Segment W μ u r s)
    (hs : s ≤ R) :
    ∀ x ∈ Ioc (r:ℝ) (s:ℝ), leftMass X x = mass μ -
      c * (marginal ((fuel α u).restrict (slab 0 R))).real (Ioc (r:ℝ) x) := by
  intro x hx
  lift x to ℝ≥0 using r.coe_nonneg.trans hx.1.le
  have ht : x ∈ Ioc r s := ⟨hx.1,hx.2⟩
  have hu' : Segment W μ u r x := fun t ht' => hu t ⟨ht'.1,ht'.2.trans ht.2⟩
  rw [leftMass,Real.toNNReal_coe,left_eq hw h ht,mass_shift hw hu' ht.1.le,marg_eq _ _ (ht.2.trans hs)]

def Atom (μ ν : Iterate.Space) (y z : ℝ) : Prop :=
  ν.toMeasure = μ.toMeasure + ENNReal.ofReal z • Measure.dirac y

theorem finite_mark (y z : ℝ) : IsFiniteMeasure (ENNReal.ofReal z • Measure.dirac y) := by
  constructor
  simp [ENNReal.ofReal_lt_top]

theorem atom_mass (he : Atom μ ν y z) (hz : 0 ≤ z) :
    mass ν = mass μ + z := by
  let : IsFiniteMeasure (ENNReal.ofReal z • Measure.dirac y) := finite_mark y z
  rw [mass,mass,he,measureReal_add_apply,Measure.real_def (ENNReal.ofReal z • Measure.dirac y)]
  simp [ENNReal.toReal_ofReal hz]

theorem atom_heat (he : Atom μ ν y z) (hz : 0 ≤ z) (hs : s ≤ T) (hA : MeasurableSet A) :
    (heat ν (T-s)).real A = (heat μ (T-s)).real A + probe T A 0 s y * z := by
  let : IsFiniteMeasure (ENNReal.ofReal z • Measure.dirac y) := finite_mark y z
  have hm : Measurable (probe T A 0 s) := (probe_meas T hA).comp
    ((measurable_const (a:=(s:ℝ))).prodMk measurable_id)
  have hi (η : Measure ℝ) [IsFiniteMeasure η] : Integrable (probe T A 0 s) η :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (pb T hA s))
  rw [heat_probe ν hA hs,heat_probe μ hA hs,he,integral_add_measure (hi _) (hi _),
    integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hz,smul_eq_mul,mul_comm z]

end G04.Dual.ArcTest
