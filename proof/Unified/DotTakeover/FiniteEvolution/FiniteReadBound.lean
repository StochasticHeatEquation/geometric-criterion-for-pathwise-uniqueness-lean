import Actual.StageMean
import Actual.StripMean
import Actual.StripOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
set_option maxHeartbeats 2000000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

-- Finite-read bound from the same finite activity measure and actual coefficient.
theorem read_bound (b : Scheme a) (hg : γ ∈ Icc (0:ℝ) 1) (w : H T)
    {ν : Measure Point} (hν : Boxes k ν) (ω : Ω) (R : ℝ) (hR : 0 ≤ R)
    (hK : ∀ s x, ‖kernel T s x‖ ≤ R) :
    ‖finiteRead ν (marked b γ k v ω) (test w)‖ ≤
       (‖w‖ * R * (k:ℝ)^γ * k) * ν.real (region k T) := by
  unfold finiteRead
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region k T) (f := fun z : Point =>
    test w (z.1,z.2.1) * marked b γ k v ω z) (by
    intro z hz
    by_cases ht : z.1 ∈ Ioc 0 (T:ℝ≥0)
    · have hy : ¬ |z.2.1| ≤ k := fun h => hz ⟨ht,h⟩
      simp [marked,Conditional.coefficient,hy]
    · simp [test,ht])]
  have hs : MeasurableSet (region k T) :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_le ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        (measurable_fst.comp measurable_snd)) measurable_const)
  letI : IsFiniteMeasure (ν.restrict (region k T)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (hν.2.1 T).lt_top⟩
  have he : ∀ᵐ z ∂ν.restrict (region k T),
      ‖test w (z.1,z.2.1) * marked b γ k v ω z‖ ≤ ‖w‖ * R * (k:ℝ)^γ * k := by
    filter_upwards [ae_restrict_of_ae hν.2.2, ae_restrict_mem hs] with z hz hz'
    rw [test, indicator_of_mem (show (z.1,z.2.1) ∈ Prod.fst ⁻¹' Ioc 0 (T:ℝ≥0) from hz'.1), marked, norm_mul, norm_mul,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (le_max_right _ _)]
    have hn : ‖⟪w,kernel T z.1 z.2.1⟫‖ ≤ ‖w‖ * R :=
      (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hK _ _) (norm_nonneg _))
    calc
      _ ≤ (‖w‖ * R) * ((k:ℝ)^γ * k) :=
        mul_le_mul hn (mul_le_mul (mark_bound b hg.1 hg.2 _ _) (max_le hz (by positivity))
          (le_max_right _ _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hb := norm_integral_le_of_norm_le_const he
  rwa [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at hb


#print axioms read_bound
end SHEClosed.Actual.Takeover
