import Unified.Theory08.WeakIntegratedPositiveEstimate
import Unified.Theory08.WeakIntegratedPositiveUniform
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Quantitative control with the same constant for each marginal.
The limit is for the fixed pair. The estimate has no limiting-rate
hypothesis and the positive part is always inside the expectation. -/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open CriticalGeometry.L40

structure PositiveWindow (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω)
    (k ρ a b C : ℝ) (E : ℕ → ℝ → ℝ → Ω → ℝ) : Prop where
  inner : ∀ n, 400*scale n < a → ∀ᵐ s ∂volume.restrict (Icc a b),
    Integrable (fun x => weight x * ∫ ω, max (E n s x ω) 0 ∂P) ∧
    ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P
  outer : ∀ n, 400*scale n < a → IntegrableOn (spatialError P E n) (Icc a b)
  loss : ∀ n, 400*scale n < a → IntegrableOn (weightedStepLoss P F Φ X Y k ρ n) (Icc a b)
  estimate : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 400*scale n < a →
    0 ≤ (∫ s in Icc a b, spatialError P E n s) ∧
    (∫ s in Icc a b, spatialError P E n s) ≤
      2*ε*C*(b-a)*(∫ x, weight x)*scale n^ρ +
        K * ∫ s in Icc a b, weightedStepLoss P F Φ X Y k ρ n s
  ratio : Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n^ρ)
    atTop (𝓝 0)
  little : (fun n => ∫ s in Icc a b, ∫ x, weight x * ∫ ω, max (E n s x ω) 0 ∂P)
    =o[atTop] (fun n => scale n^ρ)
  uniform : UniformIntegrable (normalizedField E ρ a) 1 (windowMeasure P a b)
  norm_limit : Tendsto (fun n => eLpNorm (normalizedField E ρ a n) 1 (windowMeasure P a b))
    atTop (𝓝 0)

theorem positive_window_of_sections
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sg : NonnegativeDefect P F Φ X Y k ρ)
    (bound : localInput P F Φ X Y k ρ (sectionError P F X Y u v k))
    (wx : weightInput P X k ρ (256*402) (a/400) b C)
    (wy : weightInput P Y k ρ (256*402) (a/400) b C)
    (ha : 0 < a) (ab : a < b) (hc : 0 < C)
    (ei : errorInput P F X Y u v k E) :
    PositiveWindow P F Φ X Y k ρ a b C E := by
  let L := weightedStepLoss P F Φ X Y k ρ
  let I := fun n => ∫ s in Icc a b, spatialError P E n s
  let J := fun n => ∫ s in Icc a b, L n s
  have loc := DF5.change_version ei bound
  obtain ⟨_,base⟩ := loc 1 zero_lt_one
  have p (n) (cut : 400*scale n < a) :=
    admissible_error_estimate px py mx my mf dom sg wx wy ei ab cut zero_lt_one (base n)
  have est (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 400*scale n < a →
      0 ≤ I n ∧ I n ≤ 2*ε*C*(b-a)*(∫ x, weight x)*scale n^ρ + K * J n := by
    obtain ⟨K,q⟩ := loc ε he
    refine ⟨max K 0,le_max_right _ _,?_⟩
    intro n hn
    obtain ⟨_,_,_,i,h⟩ := admissible_error_estimate px py mx my mf dom sg wx wy ei ab hn he (q n)
    have nonneg : 0 ≤ J n := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (integral_nonneg_of_ae ?_)
      have z := sg _ (scalePos n) (pow_le_one₀ (by norm_num) (by norm_num)) s
        (hn.trans_le hs.1) x
      rw [localDefect_eq] at z
      exact z
    exact ⟨i,h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) nonneg) _)⟩
  have decay : Tendsto (fun n => J n / scale n^ρ) atTop (𝓝 0) :=
    (decayOfLocal px py mx my mf dom sg a b ha ab).2.1
  have pw : 0 ≤ ∫ x, weight x := integral_nonneg fun _ => (Real.exp_pos _).le
  have hp : 0 < 2*C*(b-a)*(∫ x, weight x) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ab.le)) pw)
      zero_lt_one
  have lim : Tendsto (fun n => I n / scale n^ρ) atTop (𝓝 0) := by
    refine integratedError hp decay ?_
    intro ε he
    obtain ⟨K,_,q⟩ := est ε he
    refine ⟨K,?_⟩
    filter_upwards [scalesSmall ha] with n hn
    obtain ⟨i,h⟩ := q n (by linarith [scalePos n])
    have hs := Real.rpow_pos_of_pos (scalePos n) ρ
    refine ⟨div_nonneg i hs.le, (div_le_iff₀ hs).mpr ?_⟩
    rw [add_mul, mul_assoc K, div_mul_cancel₀ _ hs.ne']
    linarith [mul_pos he hs]
  have inner := fun n hn => (p n hn).2.1
  have outer := fun n hn => (p n hn).2.2.1
  obtain ⟨ui,nl⟩ := positive_error_uniform_integrable ei ha inner outer lim
  exact ⟨inner,outer,fun n hn => (p n hn).1,est,lim,
    Asymptotics.isLittleO_of_tendsto
      (fun n e => ((Real.rpow_pos_of_pos (scalePos n) ρ).ne' e).elim) lim,ui,nl⟩

end Unified.Theory08
