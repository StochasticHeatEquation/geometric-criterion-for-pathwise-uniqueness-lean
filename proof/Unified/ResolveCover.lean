import Unified.ResolveFlowHeat
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable measurable cover of all finite starting states.
It controls all smoothed probes of bounded mass simultaneously. No
separability in the total variation distance of the initial data is used. -/
open MeasureTheory Set Filter Real TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open HeatStart

namespace Cover
variable {r δ L ε w : ℝ}

abbrev Space := Lp ℝ 1 (volume : Measure ℝ)

def image (hr : 0 < r) (μ : State) : Space :=
  (integrable μ hr).toL1 _

lemma distance (hr : 0 < r) (μ ν : State) :
    dist (image hr μ) (image hr ν) = ∫ x, |evolve μ r x - evolve ν r x| := by
  rw [dist_edist,image,image,Integrable.edist_toL1_toL1]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable μ hr).sub' (integrable ν hr)).abs.aestronglyMeasurable]
  simp only [edist_dist,Real.dist_eq]

lemma measurable_dist (hr : 0 < r) (v : Space) :
    Measurable (fun μ => dist (image hr μ) v) := by
  have hm : Measurable (fun z : ℝ × State => evolve z.2 r z.1) :=
    measurable_uncurry_of_continuous_of_measurable (u:=fun x μ => evolve μ r x)
      (fun μ => (Mild.evolve_bounded μ hr).1)
      (fun x => Shift.Endpoint.measurable_evolve measurable_id hr x)
  have hv := memLp_one_iff_integrable.mp (Lp.memLp v)
  have he := (hm.edist ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)).lintegral_prod_left' (μ:=volume)
  convert he.ennreal_toReal using 1
  funext μ
  rw [dist_edist,image,← Integrable.toL1_coeFn v hv,Integrable.edist_toL1_toL1]
  rw [Integrable.toL1_coeFn]
  rfl

lemma exp_one {x y : ℝ} (hx : 0 ≤ x) :
    exp (-x) - exp (-y) ≤ |x-y| := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← exp_add,show -x+(x-y) = -y by ring] at hh
  refine le_trans (b:=exp (-x) * |x-y|) ?_
    (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
  linarith only [hh,mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (exp_pos (-x)).le]

lemma pair_bound (g : Probe) (hr : 0 < r) (μ ν : State) {B : ℝ}
    (hb : ∀ x, g.f x ≤ B) :
    |Gaussian.pair μ (Mild.heat g.f r) - Gaussian.pair ν (Mild.heat g.f r)| ≤
    dist (image hr μ) (image hr ν) * B := by
  have hi (ρ : State) : Integrable (fun y => evolve ρ r y * g.f y) :=
    (integrable ρ hr).mul_bdd g.f.continuous.aestronglyMeasurable
      (ae_of_all _ g.f.norm_coe_le_norm)
  rw [← Mild.pair_heat μ g.f hr,← Mild.pair_heat ν g.f hr,← integral_sub (hi μ) (hi ν),
    distance,← integral_mul_const]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono ((hi μ).sub' (hi ν)).abs
      (((integrable μ hr).sub' (integrable ν hr)).abs.mul_const _) ?_)
  intro x
  simp only [← sub_mul,abs_mul,abs_of_nonneg (g.pos x)]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem close (hδ : 0 < δ) (_hL : 0 ≤ L) (μ ν : State) (f : Probe) (hf : f.mass ≤ L)
    (hw : δ ≤ w) :
    (f.smooth w).test μ - (f.smooth w).test ν ≤
      dist (image (by positivity : 0 < (δ/2)^2) μ) (image (by positivity : 0 < (δ/2)^2) ν)
      * (2/δ*L) := by
  have hr : 0 < (δ/2)^2 := by positivity
  have hv : (δ/2)^2 ≤ w^2 - (δ/2)^2 := by nlinarith
  have hv' := hr.trans_le hv
  let g := f.flow (w^2 - (δ/2)^2)
  have he : Mild.heat g.f ((δ/2)^2) = (f.smooth w).f := by
    ext x
    rw [show g = _ from rfl, f.flow_comp hv' hr.le,add_sub_cancel, Probe.flow,
      sqrt_sq (hδ.le.trans hw)]
  refine (exp_one ((f.smooth w).pair_nonneg μ)).trans ?_
  rw [← he]
  apply pair_bound
  intro x
  refine (f.smooth_cap (sqrt_pos.mpr hv') x).trans (mul_le_mul ?_ hf f.mass_nonneg
    (by positivity))
  rw [← inv_div δ 2]
  exact inv_anti₀ (by positivity) ((sqrt_sq (by positivity : 0 ≤ δ/2)).ge.trans (sqrt_le_sqrt hv))


theorem small_cover (hδ : 0 < δ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ S : ℕ → Set State, (∀ n, MeasurableSet (S n)) ∧ (∀ μ, ∃ n, μ ∈ S n) ∧
    ∀ n, ∀ μ ∈ S n, ∀ ν ∈ S n, ∀ f : Probe, f.mass ≤ L → ∀ w ≥ δ,
      (f.smooth w).test μ - (f.smooth w).test ν ≤ ε := by
  let : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let y := denseSeq Space
  have hr : 0 < (δ/2)^2 := by positivity
  let c := ε/(2/δ*L)/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun n => {μ | dist (image hr μ) (y n) < c},
    fun _ => measurableSet_lt (measurable_dist hr _) measurable_const,
    fun μ => Metric.denseRange_iff.mp (denseRange_denseSeq _) (image hr μ) c hc,?_⟩
  intro n μ hm ν hn f hf w hw
  refine (close hδ hL.le μ ν f hf hw).trans ?_
  rw [← le_div_iff₀ (by positivity)]
  refine (dist_triangle_right _ _ (y n)).trans ?_
  have he : c+c = ε/(2/δ*L) := by unfold c; ring
  exact (add_le_add (le_of_lt hm) (le_of_lt hn)).trans_eq he

end Cover
end Unified.Resolve
