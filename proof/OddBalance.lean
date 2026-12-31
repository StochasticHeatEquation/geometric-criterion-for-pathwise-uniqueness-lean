import RetainedMean

/- Deterministic sign argument for a spatial split. The cut itself may
carry initial atoms. Its signed heat test is exactly zero. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

noncomputable def near (x y : ℝ) : Set ℝ := {z | (x-z)^2 < (y-z)^2}

theorem nearMeas (x y : ℝ) : MeasurableSet (near x y) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

theorem nearDisjoint (x y : ℝ) : Disjoint (near x y) (near y x) :=
  disjoint_left.mpr fun z h k => lt_asymm (show (x-z)^2 < (y-z)^2 from h) k

theorem heatRadial {x y t : ℝ} (h : x^2 ≤ y^2) : heatKernel t y ≤ heatKernel t x := by
  unfold heatKernel
  split
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)
  exact le_rfl

noncomputable def substart (μ : FiniteMeasure ℝ) (E : Set ℝ) : FiniteMeasure ℝ :=
  ⟨(μ : Measure ℝ).restrict E,inferInstance⟩

theorem oddStart (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HeatStart.evolve (substart μ (near x y)) t x -
    HeatStart.evolve (substart μ (near x y)) t y = oddMean μ t x y := by
  let D := substart μ (near x y)
  unfold HeatStart.evolve
  rw [← integral_sub (HeatStart.slice_integrable D ht x) (HeatStart.slice_integrable D ht y)]
  change (∫ z in near x y, heatKernel t (x-z) - heatKernel t (y-z) ∂(μ : Measure ℝ)) = _
  rw [← integral_indicator (nearMeas x y)]
  apply integral_congr_ae
  filter_upwards with z
  unfold oddValue
  by_cases h : z ∈ near x y
  · rw [indicator_of_mem h]
    exact (max_eq_left (sub_nonneg.mpr (heatRadial (le_of_lt h)))).symm
  rw [indicator_of_notMem h]
  exact (max_eq_right (sub_nonpos.mpr (heatRadial (le_of_not_gt h)))).symm

variable {n : ℕ} {A : ℝ} {σ : Measure Point} (p : Scheme) (μ : FiniteMeasure ℝ)
    (d : ℝ) (M : Tape) (T : ℝ≥0)

theorem oddCharge (h : Boxes n σ) (ha : 0 < A) (x y : ℝ) :
    let B := fun u E => ∫ z in zone n T E, ray p μ d M T A u z ∂σ
    B y (near x y) - B y univ ≤ B x (near x y) - B x univ := by
  have m := nearMeas x y
  have i := rayFinite p μ d M h T m ha x
  have j := rayFinite p μ d M h T m ha y
  have k := rayFinite p μ d M h T MeasurableSet.univ ha x
  have l := rayFinite p μ d M h T MeasurableSet.univ ha y
  dsimp only
  have switch (a b c d : ℝ) : a-b ≤ c-d ↔ a-c ≤ b-d := by constructor <;> intro h <;> linarith
  rw [switch,← integral_sub j i,← integral_sub l k,
    ← integral_indicator (zoneMeas n T m),← integral_indicator (zoneMeas n T MeasurableSet.univ)]
  refine integral_mono ((integrable_indicator_iff (zoneMeas n T m)).mpr (j.sub i))
    ((integrable_indicator_iff (zoneMeas n T MeasurableSet.univ)).mpr (l.sub k)) ?_
  intro z
  by_cases hz : z ∈ zone n T (univ : Set ℝ)
  · rw [indicator_of_mem hz]
    by_cases hw : z.2.1 ∈ near x y
    · rw [indicator_of_mem (show z ∈ zone n T (near x y) from ⟨hw,hz.2⟩)]
    rw [indicator_of_notMem (show z ∉ zone n T (near x y) from fun t => hw t.1)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (heatRadial (le_of_not_gt hw))
      (markBounds (n:=n) p _ z).1)
  rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ zone n T (near x y) from
    fun t => hz ⟨mem_univ _,t.2⟩)]

end CriticalGeometry
