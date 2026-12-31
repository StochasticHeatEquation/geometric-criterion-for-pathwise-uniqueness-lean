import Unified.Local16.CountMartingale

/-! Conditional exponential identity for each predictable finite-window
count. The compensator increment is inside the exponential expectation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (w : Test a F)

theorem count_exponential {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    {B : Set Ω} (hB : MeasurableSet[F s] B) (r : ℝ) :
    let Q := c.law D hl hu hb T
    let C := w.count D
    let A := w.charge (c.kernel l u)
    let U := fun ω => Real.exp (r * (C t ω - C s ω) - (Real.exp r - 1) * (A t ω - A s ω))
    IntegrableOn U B Q ∧ (∫ ω in B, U ω ∂Q) = Q.real B := by
  intro Q C A U
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let v := w.select hB t
  let V := fun ω => Real.exp (r * v.count D T ω - (Real.exp r - 1) * v.charge (c.kernel l u) T ω)
  have h : Integrable V Q ∧ (∫ ω, V ω ∂Q) = 1 := c.tilted_exp D hl hu hb v T r
  have he : v.count D T =ᵐ[Q] B.indicator (C t - C s) :=
    (c.law_ae D hl hu hb T).mpr (w.select_count D hB hst ht)
  have ha : v.charge (c.kernel l u) T = B.indicator (A t - A s) :=
    w.select_charge (c.kernel_pred l hu) (c.kernel_le hb) hB hst ht
  have hb' := F.le _ _ hB
  have h₁ : U =ᵐ[Q.restrict B] V := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hb'] with ω hc hw
    simp only [V,U,ha,hc,indicator_of_mem hw,Pi.sub_apply]
  have h₂ : V =ᵐ[Q.restrict Bᶜ] fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hb'.compl] with ω hc hw
    simp [V,ha,hc,indicator_of_notMem (show ω ∉ B from hw)]
  refine ⟨h.1.integrableOn.congr h₁.symm,?_⟩
  have hv := integral_add_compl hb' h.1
  rw [h.2,integral_congr_ae h₂,setIntegral_const,smul_eq_mul,mul_one,
    probReal_compl_eq_one_sub hb'] at hv
  rw [integral_congr_ae h₁]
  linarith

end Unified.Local16.Control
