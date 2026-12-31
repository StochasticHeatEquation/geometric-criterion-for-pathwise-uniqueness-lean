import MPDyadicKernel

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology CompactlySupported
noncomputable section
namespace Unified.DotTakeover.MPDyadic
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ} {α γ k ρ T h : ℝ}

variable [IsProbabilityMeasure P]

theorem D_integrable (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (k ρ : ℝ) (n : ℕ) (x : ℝ) :
    Integrable (fun w => D Φ X k ρ T n w x) P :=
  (dominatedObservation path.adapted path.initial mean mf dom (lag_range ht n).1 k T x).const_mul _

omit [IsProbabilityMeasure P] in
/-- Uniform in the center, on the same event for all x. -/
theorem D_initial (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T) (k ρ : ℝ) :
    ∀ᵐ w ∂P, ∀ x, D Φ X k ρ T 0 w x =
      T^(-ρ) * Φ (zoomState μ T k x) ∧
      D Φ X k ρ T 0 w x ≤
        T^(-ρ) * (1 + (T ^ (-k-1/2) * (μ : Measure ℝ).real univ) * heatKernel 128 0) := by
  filter_upwards [ini] with w hw
  intro x
  simp only [D,lag_zero,atZoom,sub_self,Real.toNNReal_zero,hw]
  exact ⟨trivial, mul_le_mul_of_nonneg_left ((dom _).2.trans (zoomWideMass μ ht k x))
    (Real.rpow_nonneg ht.le _)⟩

theorem start_bound (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (i : ∀ x, Integrable (fun w => D Φ X k ρ T 0 w x) P) :
    ∃ C : ℝ, ∀ x, (∫ w, D Φ X k ρ T 0 w x ∂P) ≤ C := by
  let C := T^(-ρ) * (1 + (T ^ (-k-1/2) * (μ : Measure ℝ).real univ) * heatKernel 128 0)
  refine ⟨C,fun x => ?_⟩
  have b := integral_mono_ae (i x) (integrable_const C)
    ((D_initial ini dom ht k ρ).mono fun _ hw => (hw x).2)
  rwa [integral_const,probReal_univ,one_smul] at b

/-- Includes the restart t = 0 when h = T. -/
theorem half_restart (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eigen : ∀ ν, unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (hh : 0 < h) (hle : h ≤ T) (x : ℝ) :
    P[atZoom Φ X k (h/2) T x | F (T-h).toNNReal] =ᵐ[P]
      fun w => (1/2:ℝ)^ρ * atZoom Φ X k h T x w := by
  have i := dominatedObservation path.adapted path.initial mean mf dom (half_pos hh) k T x
  have cp := zoomConditional path.adapted tr z mf (half_pos hh) (half_le_self hh.le) hle x i
  rw [show (h/2)/h = 1/2 by field_simp] at cp
  exact cp.mono fun _ hw => hw.trans (eigen _)

theorem D_step (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eigen : ∀ ν, unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (ht : 0 < T) (n : ℕ) (x : ℝ) :
    P[fun w => D Φ X k ρ T (n+1) w x | past F ht n] =ᵐ[P]
      fun w => D Φ X k ρ T n w x := by
  let h := lag T n
  have hh := lag_range ht n
  unfold D
  rw [lag_succ]
  refine (condExp_smul ((h/2)^(-ρ)) (atZoom Φ X k (h/2) T x) (F (T-h).toNNReal)).trans ?_
  filter_upwards [half_restart path mean tr z mf dom eigen hh.1 hh.2 x] with w hw
  simp only [Pi.smul_apply,smul_eq_mul,hw,← mul_assoc,h,halfNormalize hh.1]

theorem D_martingale (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (e : EigenData K k ρ Φ) (ht : 0 < T) (x : ℝ) :
    Martingale (fun n w => D Φ X k ρ T n w x) (past F ht) P := by
  refine martingale_nat ?_ (fun n => D_integrable path mean e.meas e.dom ht k ρ n x)
    (fun n => (D_step path mean tr z e.meas e.dom e.half ht n x).symm)
  intro n
  let Y := X (T-lag T n).toNNReal
  have a : Measurable[past F ht n] Y := path.adapted _
  exact (measurable_const.mul (e.meas.comp ((focusMeas _ _ _).comp a))).stronglyMeasurable

theorem D_test_martingale (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (e : EigenData K k ρ Φ) (ht : 0 < T) (g : C_c(ℝ, ℝ)) :
    Martingale (fun n w => ∫ x, g x ∂fieldMeasure (D Φ X k ρ T) n w) (past F ht) P := by
  have ad := D_meas path e.meas ht k ρ
  have nn := D_nonneg e.dom ht X k ρ
  have i := D_integrable path mean e.meas e.dom ht k ρ
  have step := D_step path mean tr z e.meas e.dom e.half ht
  obtain ⟨C,b⟩ := start_bound path.initial e.dom ht (i 0)
  have bound (n x) (_ : g x ≠ 0) : (∫ w, D Φ X k ρ T n w x ∂P) ≤ C := by
    rw [sectionMean step n x]
    exact b x
  have a (n) := (ad n).mono (MeasurableSpace.prod_mono ((past F ht).le n) le_rfl) le_rfl
  have eq (n w) : (∫ x, g x ∂fieldMeasure (D Φ X k ρ T) n w) =
      testPair g (D Φ X k ρ T n) w := testPairDensity g (a n) (nn n) w
  simp_rw [eq]
  exact martingaleTest g ad i (fun n => (spatialBounds g (a n) (nn n) (i n) (bound n)).1) step

/-- No convergence premise. Only the eigenrelation at 1/2 is needed here. -/
theorem measure_of_half (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eigen : ∀ ν, unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable[⨆ n, past F ht n] B ∧
      (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (fun n => fieldMeasure (D Φ X k ρ T) n w) (B w) ∧
        vagueOn (fun n => fieldMeasure (D Φ X k ρ T) n w) (B w) := by
  have i := D_integrable path mean mf dom ht k ρ
  obtain ⟨C,b⟩ := start_bound path.initial dom ht (i 0)
  exact martingaleMeasure (f := D Φ X k ρ T) (G := past F ht)
    (D_meas path mf ht k ρ) (D_nonneg dom ht X k ρ) i
    (fun _ _ => ⟨C,fun x _ => b x⟩) (D_step path mean tr z mf dom eigen ht)
    (D_finite dom ht X k ρ)

end Unified.DotTakeover.MPDyadic
