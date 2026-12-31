import Group07.ClockStrong
import Group07.Direct

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight RealInnerProductSpace

variable {a γ t : ℝ} {δ : Index} {C : ℝ≥0∞}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}


open Unified.Group07

/-- Canonical L² class of the supplied field on the open real strip. -/
def stripVector {Ω : Type*} (t : ℝ) (v : Paths.Field Ω) (ω : Ω) : Lp ℝ 2 (box t) := by
  classical
  exact if h : MemLp (value (slices v ω)) 2 (box t) then h.toLp _ else 0

theorem stripVector_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Paths.Field Ω}
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω)) (t : ℝ) :
    ∀ᵐ ω ∂P, (stripVector t v ω : Plane → ℝ) =ᵐ[box t] value (slices v ω) := by
  obtain ⟨T,hT⟩ := exists_nat_ge t
  have hsub : box t ≤ Clock.spaceTime T := by
    rw [strip_box]
    unfold box
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) le_rfl
  filter_upwards [hv] with ω hw
  have hm := (hw.two T).mono_measure hsub
  rw [stripVector,dif_pos hm]
  exact hm.coeFn_toLp

theorem real_version_meas {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {v : Paths.Field Ω} (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω)) {Y : Ω → Lp ℝ 2 (box t)}
    (hy : ∀ᵐ ω ∂P, (Y ω : Plane → ℝ) =ᵐ[box t] value (slices v ω)) :
    AEStronglyMeasurable Y P := by
  obtain ⟨T,hT⟩ := exists_nat_ge t
  have hsub : box t ≤ Clock.spaceTime T := by
    rw [strip_box]
    unfold box
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) le_rfl
  refine ((restrictL2 hsub).continuous.comp_aestronglyMeasurable
    (X_meas T hp (path_rep hv)).aestronglyMeasurable).congr ?_
  filter_upwards [hy,X_ae T hp (path_rep hv)] with ω hw he
  apply Lp.ext
  filter_upwards [restrictL2_ae hsub (X T v ω),ae_mono hsub he,hw] with z h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

/-- Any given L² representative of the actual field, in the specified basis. -/
theorem projection_version_original (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b)
    (Y : ∀ n, Ωn n → Lp ℝ 2 (box t))
    (hy : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, (Y n ω : Plane → ℝ) =ᵐ[box t] value (slices (u n) ω))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖Y n ω -
      (prefixSpace e m).starProjection (Y n ω)‖ₑ ∂Pn n)) atTop (𝓝 0) := by
  obtain ⟨hv,dr⟩ := original_inputs μ b h u hp driver
  simpa only [basisTail_apply] using heat_projection_tail μ b h u ht hp hv dr Y hy e

theorem heat_projection_original (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖stripVector t (u n) ω -
      (prefixSpace e m).starProjection (stripVector t (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0) := by
  have hv := (original_inputs μ b h u hp driver).1
  exact projection_version_original μ b h u ht hp driver (fun n => stripVector t (u n))
    (fun n hn => stripVector_ae (hv n hn) t) e

omit [∀ n, IsProbabilityMeasure (Pn n)] in
/-- The zero space needs no fictitious infinite orthonormal basis. -/
theorem heat_projection_empty (u : ∀ n, Paths.Field (Ωn n))
    (A : ℕ → Lp ℝ 2 (box 0) →L[ℝ] Lp ℝ 2 (box 0)) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖stripVector 0 (u n) ω -
      A m (stripVector 0 (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0) := by
  let B := fun m => ContinuousLinearMap.id ℝ (Lp ℝ 2 (box 0)) - A m
  have he (m) (x : Lp ℝ 2 (box 0)) : x - A m x = B m x := rfl
  simp_rw [he]
  exact zero_box_tail Pn (fun n => stripVector 0 (u n)) B

end SHEUnified.K2

#check SHEUnified.K2.stripVector_ae
#print axioms SHEUnified.K2.stripVector_ae
#check SHEUnified.K2.real_version_meas
#print axioms SHEUnified.K2.real_version_meas
#check SHEUnified.K2.projection_version_original
#print axioms SHEUnified.K2.projection_version_original
#check SHEUnified.K2.heat_projection_original
#print axioms SHEUnified.K2.heat_projection_original
#check SHEUnified.K2.heat_projection_empty
#print axioms SHEUnified.K2.heat_projection_empty
