import Unified.Local16.CountMoment

/-! Exact conditional isometry for tilted indicator counts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (w : Test a F)

theorem count_square (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let C := w.count D
    let A := w.charge (c.kernel l u)
    Integrable (fun ω => (C T ω - A T ω)^2) Q ∧
      (∫ ω, (C T ω - A T ω)^2 ∂Q) = ∫ ω, A T ω ∂Q := by
  intro Q C A
  have hc : Measurable (C T) := (w.count_predictable D T).mono (F.le _) le_rfl
  have ha : Measurable (A T) :=
    (w.charge_adapted (c.kernel_pred l hu) T).mono (F.le _) le_rfl
  refine CountMoment.count_variance (K := Real.exp 1 * (intensity a).real w.A.carrier)
    hc ha (c.tilted_charge_integrable D hl hu hb w T) ?_ ?_ ?_ (c.tilted_exp D hl hu hb w T)
  · intro ω
    apply integral_nonneg
    intro p
    rcases w.binary (ω,p) with h | h <;> simp [h]
  · intro ω
    apply integral_nonneg
    intro p
    unfold Test.weight
    rcases w.binary (ω,p) with h | h <;> simp [h,(Real.exp_pos _).le]
  · intro ω
    exact (le_abs_self _).trans
      (w.section_bound (w.weight_bound (c.kernel_le hb)) (w.weight_support _) T ω)

theorem count_second {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    {B : Set Ω} (hB : MeasurableSet[F s] B) :
    let Q := c.law D hl hu hb T
    let A := w.charge (c.kernel l u)
    let L := fun r ω => w.count D r ω - A r ω
    IntegrableOn (fun ω => (L t ω - L s ω)^2) B Q ∧
      (∫ ω in B, (L t ω - L s ω)^2 ∂Q) = ∫ ω in B, A t ω - A s ω ∂Q := by
  intro Q A L
  let v := w.select hB t
  let J := fun ω => (L t ω - L s ω)^2
  have he : v.count D T =ᵐ[Q] B.indicator (w.count D t - w.count D s) :=
    (c.law_ae D hl hu hb T).mpr (w.select_count D hB hst ht)
  have ha : v.charge (c.kernel l u) T = B.indicator (A t - A s) :=
    w.select_charge (c.kernel_pred l hu) (c.kernel_le hb) hB hst ht
  have hj : (fun ω => (v.count D T ω - v.charge (c.kernel l u) T ω)^2) =ᵐ[Q]
      B.indicator J := by
    filter_upwards [he] with ω hw
    rw [hw,ha]
    by_cases h : ω ∈ B
    · simp only [indicator_of_mem h,Pi.sub_apply,J,L]
      ring
    · simp [indicator_of_notMem h]
  obtain ⟨hi,hm⟩ := c.count_square D hl hu hb v T
  have hb' := F.le _ _ hB
  rw [integral_congr_ae hj,ha,integral_indicator hb',integral_indicator hb'] at hm
  exact ⟨(integrable_indicator_iff hb').mp (hi.congr hj),hm⟩

end Unified.Local16.Control
