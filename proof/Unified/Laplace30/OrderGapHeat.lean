import Unified.Laplace30.OrderGapMax
import GridFlow

/-! Pointwise generator estimate at the Dirichlet boundary and the
exact killed heat semigroup, with time measured by Theory11.clock. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Matrix Matrix.Norms.Operator
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock)
open Theory12 (sites semigroup gen gen_test zeroOutside)
open Theory12.DC30 (sliceClock massOp homogeneous_deriv homogeneous moving forcingPath)
set_option maxHeartbeats 420000

theorem killed_drift {D : Finset ℤ} (u : D → ℝ) {l B : ℝ} (hl : 0 < l)
    (hb : 0 ≤ B) (hu : ∀ j, u j ≤ B) (i : D) :
    (gen D l *ᵥ u) i ≤ (l^2)⁻¹ * (B - u i) := by
  have ha (k : ℤ) : zeroOutside D u k ≤ B := by
    unfold zeroOutside
    split
    · exact hu _
    · exact hb
  rw [gen_test]
  field_simp
  linarith only [ha (i.val+1),ha (i.val-1)]

theorem slice_to_real (s t : ℝ≥0) (g : ℝ → ℝ) :
    (∫ r in Ioc s t, g (r:ℝ) ∂clock) = ∫ r in Ioc (s:ℝ) (t:ℝ), g r := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (s:ℝ) (t:ℝ) = Ioc s t := by ext r; simp
  rw [← he.integral_map g, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      clock,he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (s:ℝ) (t:ℝ) ⊆ Ici 0 from
        fun _ hx => s.val_nonneg.trans hx.1.le)]

variable {n : ℕ}
def exactHeat (x : sites n → ℝ) (r : ℝ) := semigroup n r *ᵥ x

theorem exact_zero (x : sites n → ℝ) : exactHeat x 0 = x := by
  simp [exactHeat,semigroup]

theorem exact_deriv (x : sites n → ℝ) (i : sites n) (r : ℝ) :
    HasDerivAt (fun u => exactHeat x u i) ((massOp n *ᵥ exactHeat x r) i) r := by
  have hmov (s : ℝ) : moving x (fun _ => 0) s = x := by
    funext j
    simp [moving,forcingPath]
  simpa [exactHeat,homogeneous,hmov] using
    (homogeneous_deriv x (J := fun _ => 0) (fun _ => continuous_const) i r)

theorem exact_cont (x : sites n → ℝ) : Continuous (exactHeat x) :=
  continuous_pi fun i => continuous_iff_continuousAt.mpr fun r =>
    (exact_deriv x i r).continuousAt

theorem exact_slice (x : sites n → ℝ) (i : sites n) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun u : ℝ≥0 => (massOp n *ᵥ exactHeat x u) i) (sliceClock s t) ∧
    exactHeat x t i - exactHeat x s i =
      ∫ u in Ioc s t, (massOp n *ᵥ exactHeat x u) i ∂clock := by
  let g (u : ℝ) := (massOp n *ᵥ exactHeat x u) i
  have hc : Continuous g := by
    simp only [g,Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp (exact_cont x))
  constructor
  · have hv := hc.comp NNReal.continuous_coe
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := s) (b := t)).image hv.norm).bddAbove
    exact (integrable_const (μ := sliceClock s t) C).mono' hv.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        hC ⟨r,Ioc_subset_Icc_self hr,rfl⟩)
  · rw [slice_to_real s t g,← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => exactHeat x u i)
      (f' := g) (fun r _ => exact_deriv x i r) (hc.intervalIntegrable _ _)).symm

end Unified.Laplace30.DualOrder.Gap
