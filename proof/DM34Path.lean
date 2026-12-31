import MarkedPass
import Unified.Theory11.Unconditional
import Unified.Theory11.LargeCut

/-! Backward variation for the real càdlàg vector. The differentiable factor
is the continuous drift primitive, with a right derivative at jump times. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {I : Finset ℤ} {L : Model I} {x : Theory11.State I}
    {Y : Ω → Theory11.Path I}

variable {w : Theory11.Path (sites n)} {v : Theory11.State (sites n)} {b : ℝ}

def traj (w : Theory11.Path (sites n)) (r : ℝ) := w r.toNNReal
def residualAt (v : Theory11.State (sites n)) (w : Theory11.Path (sites n))
    (t : ℝ) (j : sites n) := traj w t j - driftPath v (traj w) t j

theorem path_int {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (hb : 0 ≤ b) :
    IntervalIntegrable (fun r : ℝ => z r.toNNReal) volume 0 b := by
  have hi : IntegrableOn z (Ioc 0 b.toNNReal) clock := by
    obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact
      (hz.continuous_comp continuous_norm) (isCompact_Icc (a := (0:ℝ≥0)) (b := b.toNNReal))).bddAbove
    refine (integrableOn_const (μ := clock) (s := Ioc 0 b.toNNReal) (C := B)
      (by rw [clock_Ioc (show 0 ≤ b.toNNReal from bot_le)]; finiteness)).mono'
      hz.isRightContinuous.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hB ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩
  simpa only [Real.coe_toNNReal _ hb] using (clock_pull _ _).2 hi

theorem gen_cont (i : sites n) :
    Continuous (fun u : Theory11.State (sites n) => (gen (sites n) (1/n) *ᵥ u) i) := by
  simp only [Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem primitive_cont (hw : IsCadlag w) (v : Theory11.State (sites n)) (hb : 0 ≤ b)
    (j : sites n) : ContinuousOn (fun r => driftPath v (traj w) r j) (uIcc 0 b) := by
  have h := path_int (hw.continuous_comp (gen_cont j)) hb
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb eNorm_ne_top).mp h
  rw [← uIcc_of_le hb] at hi
  exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hi)

theorem primitive_deriv (hw : IsCadlag w) (v : Theory11.State (sites n)) (hb : 0 ≤ b)
    (j : sites n) :
    HasDerivWithinAt (fun r => driftPath v (traj w) r j)
      ((gen (sites n) (1/n) *ᵥ traj w b) j) (Ioi b) b := by
  let f := fun t => (gen (sites n) (1/n) *ᵥ w t) j
  have hf : IsCadlag f := hw.continuous_comp (gen_cont j)
  have hm := hf.isRightContinuous.measurable.comp continuous_real_toNNReal.measurable
  have hc : ContinuousWithinAt (fun r : ℝ => f r.toNNReal) (Ioi b) b := by
    apply (hf.isRightContinuous b.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
    intro r hr
    change b.toNNReal < r.toNNReal
    exact_mod_cast (show (b.toNNReal : ℝ) < r.toNNReal by
      rw [Real.coe_toNNReal _ hb,Real.coe_toNNReal _ (hb.trans (le_of_lt hr))]; exact hr)
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici b)
    (path_int hf hb) hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _).mono Ioi_subset_Ici_self

theorem product_deriv (hw : IsCadlag w) (v : Theory11.State (sites n)) (b s : ℝ)
    (hs : 0 ≤ s) (i : sites n) :
    HasDerivWithinAt (fun r => (semigroup n (b-r) *ᵥ driftPath v (traj w) r) i)
      ((flux n (b-s) *ᵥ residualAt v w s) i) (Ioi s) s := by
  let G := gen (sites n) (1/n)
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
    (entry_back i j b s).hasDerivWithinAt.mul (primitive_deriv hw v hs j))
  have eq : residualAt v w s = traj w s - driftPath v (traj w) s := rfl
  rw [eq, Matrix.mulVec_sub, show (flux n (b-s) *ᵥ traj w s) =
      semigroup n (b-s) *ᵥ (G *ᵥ traj w s) by rw [Matrix.mulVec_mulVec]; rfl]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg, add_comm] at hd ⊢
  exact hd

theorem jump_variation (hw : IsCadlag w) (v : Theory11.State (sites n))
    (hb : 0 ≤ b) (i : sites n) :
    traj w b i - (semigroup n b *ᵥ v) i =
      ∑ j, ((1 : Matrix (sites n) (sites n) ℝ) i j * residualAt v w b j +
        ∫ s in (0:ℝ)..b, flux n (b-s) i j * residualAt v w s j) := by
  have hD := primitive_cont hw v hb
  have hi (j : sites n) :
      IntervalIntegrable (fun s => flux n (b-s) i j * residualAt v w s j) volume 0 b := by
    exact ((path_int (hw.continuous_comp (continuous_apply j)) hb).sub
      (hD j).intervalIntegrable).continuousOn_mul
      ((flux_cont i j).comp (continuous_const.sub continuous_id)).continuousOn
  have hc : ContinuousOn (fun r => (semigroup n (b-r) *ᵥ driftPath v (traj w) r) i)
      (Icc 0 b) := by
    rw [← uIcc_of_le hb]
    simp only [Matrix.mulVec,dotProduct]
    exact continuousOn_finsetSum _ fun j _ =>
      ((entry_cont i j).comp (continuous_const.sub continuous_id)).continuousOn.mul (hD j)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f' := fun s => ∑ j, flux n (b-s) i j * residualAt v w s j) hb hc
    (fun s hs => product_deriv hw v b s hs.1.le i)
    (by rw [show (fun s => ∑ j, flux n (b-s) i j * residualAt v w s j) =
        ∑ j, fun s => flux n (b-s) i j * residualAt v w s j by ext; simp]
        exact IntervalIntegrable.sum Finset.univ fun j _ => hi j)
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j), sub_self, sub_zero,
    show semigroup n 0 = 1 by simp [semigroup], Matrix.one_mulVec,
    show driftPath v (traj w) 0 = v by ext; simp [driftPath]] at h
  rw [Finset.sum_add_distrib,
    show (∑ j, (1 : Matrix (sites n) (sites n) ℝ) i j * residualAt v w b j)
      = residualAt v w b i from congrFun (Matrix.one_mulVec (residualAt v w b)) i,h]
  unfold residualAt
  ring

end Unified.Laplace30.DualOrder.Mesh
