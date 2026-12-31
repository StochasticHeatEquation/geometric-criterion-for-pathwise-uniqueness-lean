import Unified.DotTakeover.G04PieceR14
import Unified.DotTakeover.G04Laplace.G04FwdGaussBackwardR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

/-- Adjoint heat propagation of an arbitrary bounded continuous test. -/
theorem heat_contract_bcf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ →ᵇ ℝ) (y : ℝ) :
    Kt (Mild.heat f b) a y = Mild.heat f (b+a) y := by
  have hi := joint_integrable (kernel_int ha y) (measurable_const (a:=b)) measurable_id
    (ae_of_all _ fun _ => hb)
  have eq := pair (l:=fun _ => b) (y:=id) (g:=fun x => heatKernel a (x-y)) hi
    f.continuous.measurable (fun x => f.norm_coe_le_norm x)
  simp only [id_eq,integral_heatKernel_mul_heatKernel hb ha] at eq
  have he : Kt (Mild.heat f b) a y = ∫ x, Kt f b x * heatKernel a (x-y) := by
    change (∫ x, heatKernel a (x-y) * Mild.heat f b x) = _
    apply integral_congr_ae
    filter_upwards with x
    rw [← kernel_bcf f hb,mul_comm]
  rw [he,← eq,← kernel_bcf f (add_pos hb ha)]
  rfl

def weightedPair (R : ℝ) (f : ℝ →ᵇ ℝ) (ν : Iterate.Space) (s : ℝ≥0) :=
  Gaussian.pair ν (Mild.heat f (R-s))

theorem weightedPair_nonneg (R : ℝ) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x)
    (ν : Iterate.Space) (s : ℝ≥0) : 0 ≤ weightedPair R f ν s :=
  integral_nonneg fun _ => G04.Dual.Forward.heat_nn f hfn _ _

variable {c α R : ℝ} {μ ν : Iterate.Space} {W : Iterate.Family} {r s : ℝ≥0}
    {u : Profile}

/-- Exact deterministic absorbing segment tested by a backward heat function.
Uses the original global absorption flow, not a new approximation. -/
theorem weighted_transport (hw : GlobalLaw α c W) (μ : Iterate.Space)
    (hr : r ≤ s) (hR : (s:ℝ) < R) (f : ℝ →ᵇ ℝ) :
    weightedPair R f (flow W μ (s-r)) s = weightedPair R f μ r -
      c * ∫ p, Mild.heat f (R-(r+p.1)) p.2 * W μ p.1 p.2 ^ α ∂strip ((s:ℝ)-r) := by
  rcases eq_or_lt_of_le hr with e|h
  · subst r
    simp [flow,strip]
  have ht : 0 < ((s-r:ℝ≥0):ℝ) := tsub_pos_of_lt h
  have he : Measurable (Mild.heat f (R-s)) :=
    (Mild.heat_cont f).measurable.comp (measurable_const.prodMk measurable_id)
  unfold weightedPair Gaussian.pair
  rw [flow,ite_eq_right (tsub_pos_of_lt h).ne',
    weak hw μ ht he (fun x => Mild.heat_bound f (R-s) x),NNReal.coe_sub hr]
  have hd : 0 < (s:ℝ)-r := sub_pos.mpr h
  have hR' : 0 < R-(s:ℝ) := sub_pos.mpr hR
  simp_rw [heat_contract_bcf hd hR',show R-(s:ℝ)+(s-r) = R-r by ring]
  congr 2
  apply integral_congr_ae
  filter_upwards [strip_pos ((s:ℝ)-r)] with p hp
  rw [heat_contract_bcf (sub_pos.mpr hp.2) hR',
    show R-(s:ℝ)+(s-r-p.1) = R-(r+p.1) by ring]

theorem weighted_shift (hw : GlobalLaw α c W) (hu : Segment W μ u r s)
    (hr : r ≤ s) (hR : (s:ℝ) < R) (f : ℝ →ᵇ ℝ) :
    weightedPair R f (flow W μ (s-r)) s = weightedPair R f μ r -
      c * ∫ p in slab r s, Mild.heat f (R-p.1) p.2 ∂fuel α u := by
  rw [weighted_transport hw μ hr hR f,slab_integral hw hu]

theorem weighted_atom {y z : ℝ} (he : Atom μ ν y z) (hz : 0 ≤ z) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    weightedPair R f ν s = weightedPair R f μ s + Mild.heat f (R-s) y * z := by
  let : IsFiniteMeasure (ENNReal.ofReal z • Measure.dirac y) := finite_mark y z
  have hm : Measurable (Mild.heat f (R-s)) :=
    (Mild.heat_cont f).measurable.comp (measurable_const.prodMk measurable_id)
  have hi (η : Measure ℝ) [IsFiniteMeasure η] : Integrable (Mild.heat f (R-s)) η :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖ (ae_of_all _ (Mild.heat_bound f (R-s)))
  unfold weightedPair Gaussian.pair
  rw [he,integral_add_measure (hi _) (hi _),integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal hz,smul_eq_mul,mul_comm z]

end G04.Dual.ArcTest
#print axioms G04.Dual.ArcTest.heat_contract_bcf
#print axioms G04.Dual.ArcTest.weighted_transport
#print axioms G04.Dual.ArcTest.weighted_shift
#print axioms G04.Dual.ArcTest.weighted_atom
