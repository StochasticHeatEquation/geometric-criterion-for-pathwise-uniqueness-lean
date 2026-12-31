import Unified.Local17.PhysicalAverage
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A single compactly supported smooth test at the Dirac mass forces
a positive lower bound on the narrow heat read at the discrete scale. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal ContDiff

noncomputable section
namespace Unified.Local17.Physical

theorem region_state {L : ℝ} (hl : 0 < L) {μ : FM} (hμ : μ ∈ region L) :
    ∃ x ∈ box Y Z L, x.val = μ := by
  have nz : μ ≠ 0 := by
    intro h
    have a := hμ.1
    rw [h,moment_zero] at a
    exact (inv_pos.mpr hl).not_ge a
  exact ⟨⟨μ,nz⟩,⟨hμ.2,hμ.1⟩,rfl⟩

theorem narrow_access {K : Law} {k b L : ℝ}
    (access : zoomAccess K k b) (hl : 0 < L) (ne : (region L).Nonempty) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ μ ∈ region L,
      ENNReal.ofReal p ≤ full K k b μ {ν | a ≤ moment ν 1} := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := fun x => bump x * heatKernel 1 x
  have smooth : ContDiff ℝ ∞ f := by
    apply bump.contDiff.mul
    unfold heatKernel
    simp only [ite_eq_left zero_lt_one]
    fun_prop
  have supp : HasCompactSupport f := bump.hasCompactSupport.mul_right
  let π : State := ⟨⟨Measure.dirac (0:ℝ),inferInstance⟩,by
    intro h
    have e : Measure.dirac (0 : ℝ) = 0 := congrArg (fun μ : FM => μ.toMeasure) h
    simpa using congrArg (fun m : Measure ℝ => m univ) e⟩
  have ep : test f π = heatKernel 1 0 := by
    change (∫ x, f x ∂Measure.dirac (0:ℝ)) = _
    rw [integral_dirac]
    change bump 0 * _ = _
    rw [bump.one_of_mem_closedBall (by simp [bump]), one_mul]
  let a := heatKernel 1 0 / 2
  have ap := half_pos (heatKernel_pos zero_lt_one 0)
  obtain ⟨μ,hμ⟩ := ne
  obtain ⟨x,hx,_⟩ := region_state hl hμ
  obtain ⟨p,hp,h⟩ := access L hl ⟨x,hx⟩ π 1 (fun _ => f) (fun _ => smooth)
    (fun _ => supp) a ap
  refine ⟨a,p,ap,hp,fun ν hν => ?_⟩
  obtain ⟨y,hy,rfl⟩ := region_state hl hν
  rw [full, Kernel.map_apply _ (focus_meas _ _ _), Measure.map_apply (focus_meas _ _ _)
    (measurableSet_le measurable_const (moment_meas zero_lt_one))]
  refine (h y hy).trans (measure_mono (preimage_mono ?_))
  intro ξ hξ
  have d := (abs_lt.mp (hξ.2 0)).1
  change -a < (∫ z, f z ∂(ξ : Measure ℝ)) - test f π at d
  rw [ep] at d
  change a ≤ moment ξ 1
  refine le_trans ?_ (integral_mono (smooth.continuous.integrable_of_hasCompactSupport supp)
    (moment_int ξ zero_lt_one) (show f ≤ heatKernel 1 from fun z =>
      mul_le_of_le_one_left (heatKernel_nonneg _ _) bump.le_one))
  unfold a at d ⊢
  linarith

end Unified.Local17.Physical
