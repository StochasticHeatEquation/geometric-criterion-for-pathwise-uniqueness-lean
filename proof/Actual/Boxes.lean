import Actual.Averaged

open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {k : ℕ} {u : Paths.Field Ω}

/-- Finite activity of the prelimit counting measure or its compensator.
In the Gaussian approximation the marks equal 1/k and in the stable one
they belong to [1/k,k]. Only the upper cutoff is needed here. -/
def region (k : ℕ) (T : ℝ≥0) :=
  {z : Stable.Point | z.1 ∈ Ioc 0 T ∧ |z.2.1| ≤ k}

def Boxes (k : ℕ) (ν : Measure Stable.Point) :=
  SFinite ν ∧ (∀ T, ν (region k T) ≠ ∞) ∧ ∀ᵐ z ∂ν, z.2.2 ≤ (k:ℝ)

theorem mark_bound (b : Scheme a) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (y : ℝ) (r : ℝ≥0) :
    (coefficient b γ k y r).toReal ≤ (k:ℝ)^γ := by
  classical
  have h (ξ : ℝ) (hξ : 0 ≤ ξ) :
      (ENNReal.ofReal ((min (r:ℝ) k + ξ)^γ - ξ^γ)).toReal ≤ (k:ℝ)^γ := by
    have hmin : 0 ≤ min (r:ℝ) k := by positivity
    rw [ENNReal.toReal_ofReal',max_le_iff]
    exact ⟨sub_le_iff_le_add.mpr ((Real.rpow_add_le_add_rpow hmin hξ hg hg').trans
      (add_le_add (Real.rpow_le_rpow hmin (min_le_right _ _) hg) le_rfl)),by positivity⟩
  unfold coefficient
  split_ifs
  · cases b with
    | power => exact h _ (by positivity)
    | regularized ξ hξ A _ _ _ =>
      dsimp only
      split
      · exact h _ hξ.le
      · simp only [ENNReal.toReal_zero]
        positivity
  · simp only [ENNReal.toReal_zero]
    positivity

omit m in
theorem mark_meas (b : Scheme a) (γ : ℝ) (k : ℕ) (ω : Ω)
    (hu : Measurable fun z : ℝ≥0 × ℝ => u z.1 ω z.2) :
    Measurable (marked b γ k u ω) := by
  classical
  have hx : Measurable (fun z : Stable.Point => z.2.1) := measurable_fst.comp measurable_snd
  have hv := NNReal.continuous_coe.measurable.comp (hu.comp (measurable_fst.prodMk hx))
  have hc : Measurable (fun z : Stable.Point => coefficient b γ k z.2.1 (u z.1 ω z.2.1)) := by
    unfold coefficient
    apply Measurable.ite (measurableSet_le ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp hx) measurable_const) _ measurable_const
    cases b with
    | power => exact ((((hv.min measurable_const).add_const _).pow_const γ).sub_const _).ennreal_ofReal
    | regularized ξ _ A hA _ _ =>
      exact Measurable.ite (hx hA.measurableSet)
        ((((hv.min measurable_const).add_const _).pow_const γ).sub_const _).ennreal_ofReal measurable_const
  exact hc.ennreal_toReal.mul ((measurable_snd.comp measurable_snd).max measurable_const)

omit m in
theorem active_int (b : Scheme a) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ω : Ω)
    (hu : Measurable fun z : ℝ≥0 × ℝ => u z.1 ω z.2)
    {ν : Measure Stable.Point} (h : Boxes k ν) (f : ℝ →ᵇ ℝ) (T : ℝ≥0) :
    Integrable (activeValue (marked b γ k u ω) f T) ν := by
  have hb : Measurable (block 0 T f) := by simpa using (block_good 0 T 1 f).1
  have hm : Measurable (activeValue (marked b γ k u ω) f T) :=
    (hb.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (mark_meas b γ k ω hu)
  have hs : MeasurableSet (region k T) :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_le ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp (measurable_fst.comp measurable_snd)) measurable_const)
  have hi : IntegrableOn (fun _ => ‖f‖*((k:ℝ)^γ*k)) (region k T) ν :=
    integrableOn_const (h.2.1 T)
  apply (hi.integrable_indicator hs).mono' hm.aestronglyMeasurable
  filter_upwards [h.2.2] with z hz
  by_cases ht : z.1 ∈ Ioc 0 T
  · by_cases hy : |z.2.1| ≤ k
    · rw [indicator_of_mem (show z ∈ region k T from ⟨ht,hy⟩),activeValue,block,indicator_of_mem ht,
        marked,norm_mul,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_mul (f.norm_coe_le_norm _)
        (mul_le_mul (mark_bound b hg hg' _ _) (max_le hz (by positivity))
          (le_max_right _ _) (by positivity)) (by positivity) (norm_nonneg _)
    · rw [indicator_of_notMem (show z ∉ region k T from fun h => hy h.2)]
      simp [activeValue,marked,coefficient,hy]
  · rw [indicator_of_notMem (show z ∉ region k T from fun h => ht h.1)]
    simp [activeValue,block,ht]

theorem finite_on_boxes (b : Scheme a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u) {N : Ω → Measure Stable.Point}
    {ν : Measure Stable.Point} (hN : ∀ᵐ ω ∂P, Boxes k (N ω)) (hν : Boxes k ν) (f : ℝ →ᵇ ℝ) :
    FiniteOn P N ν (marked b γ k u) f := by
  refine ⟨hν.1,?_⟩
  filter_upwards [hN] with ω hw
  have hm : Measurable (fun z : ℝ≥0 × ℝ => u z.1 ω z.2) :=
    (predictable_measurable F hu).comp (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop)
  exact ⟨hw.1,fun T => ⟨active_int b hg hg' ω hm hw f T,active_int b hg hg' ω hm hν f T⟩⟩
end SHEClosed.Actual
