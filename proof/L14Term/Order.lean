import L14Term.Tight
import DotL14PositiveThreshold
import DotL14RegularMarginal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace SHEUnified.L14Term
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable

open SHEClosed.Actual SHEClosed.Actual.Slice Stable SHEClosed.Actual.Tight
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Driven SHEClosed.Joint
open SHEClosed.Actual.Limit SHEClosed.Conditional
open SHEUnified.Group12.Terminal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P]
    {k : ℕ} {μ ν : FM} {a γ : ℝ} {δ : Stable.Index} {t : ℝ≥0} {b : Scheme a}


theorem coefficient_order (b : Scheme a) (hγ : 0 ≤ γ) (k : ℕ) (y : ℝ)
    {u v : ℝ≥0} (h : u ≤ v) :
    (coefficient b γ k y u).toReal ≤ (coefficient b γ k y v).toReal := by
  have hh (ξ : ℝ) (hx : 0 ≤ ξ) :
      (ENNReal.ofReal ((min (u:ℝ) k + ξ)^γ - ξ^γ)).toReal ≤
      (ENNReal.ofReal ((min (v:ℝ) k + ξ)^γ - ξ^γ)).toReal := by
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    exact ENNReal.ofReal_le_ofReal (sub_le_sub
      (Real.rpow_le_rpow (by positivity)
        (add_le_add (min_le_min_right _ (NNReal.coe_le_coe.mpr h)) le_rfl) hγ) le_rfl)
  unfold SHEClosed.Conditional.coefficient
  dsimp only
  by_cases yk : |y| ≤ k
  · rw [ite_eq_left yk,ite_eq_left yk]
    cases b with
    | power => exact hh _ (by positivity)
    | regularized ξ hξ A _ _ _ =>
      by_cases hy : y ∈ A
      · simpa only [ite_eq_left hy] using hh ξ hξ.le
      simp [hy]
  rw [ite_eq_right yk,ite_eq_right yk]

/-- The comparison is for the actual post-addition observation. -/
theorem observation_order (D : MarkedPRM δ P F) (L : Layer δ k) (b : Scheme a)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (hm : μ.toMeasure ≤ ν.toMeasure) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (observation D L μ b hk hg t ω).toMeasure ≤
      (observation D L ν b hk hg t ω).toMeasure := by
  filter_upwards [sparse_history D L,finite_identity D L μ b hk hg,
    finite_identity D L ν b hk hg] with ω hs hu hv
  have e (x : ℝ) : stage D L μ b hk hg t ω x ≤ stage D L ν b hk hg t ω x :=
    Real.toNNReal_mono (field_order (recipe L b hk hg) hm (by positivity : 0 < 1/(k:ℝ))
      (hs t) (NNReal.coe_pos.mpr ht) x)
  rw [(hu t ht).1,(hv t ht).1]
  refine add_le_add (withDensity_mono (ae_of_all _ fun x => ENNReal.coe_le_coe.mpr (e x))) ?_
  refine Measure.map_mono (withDensity_mono (ae_of_all _ fun z => ?_))
    (measurable_fst.comp measurable_snd)
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hz : z.1 = t
  · rw [ite_eq_left hz,ite_eq_left hz]
    unfold marked
    rw [hz]
    exact mul_le_mul_of_nonneg_right (coefficient_order b hg.1 k _ (e _)) (le_max_right ..)
  rw [ite_eq_right hz,ite_eq_right hz]

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.coefficient_order
#print axioms SHEUnified.L14Term.observation_order
