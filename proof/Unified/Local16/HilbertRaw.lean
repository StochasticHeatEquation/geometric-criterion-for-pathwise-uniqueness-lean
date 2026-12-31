import Unified.Local16.HilbertMart

/-! Realization by the original random measure and the actual tilted
compensator, simultaneously at every time. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]
  [CompleteSpace E]

theorem hilbert_raw (w : ι → Test a F) (v : ι → E) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let J := fun t ω => ∑ i, (w i).noise D (c.kernel l u) t ω • v i
    let H := Test.elementary w v
    ∀ᵐ ω ∂Q, ∀ t, J t ω =
      (∫ p in before t, H (ω,p) ∂D.N ω) -
        ∫ p in before t, (1+c.field l u (ω,p)) • H (ω,p) ∂intensity a := by
  intro Q J H
  apply (c.law_ae D hl hu hb T).mpr
  filter_upwards [ae_all_iff.mpr (fun i => D.version (w i).A)] with ω hw
  intro t
  have hi (i) : IntegrableOn (fun p => (w i).k (ω,p)) (before t) (D.N ω) :=
    (MarkedPRM.finite_section (w i).A (w i).pred (w i).bound (w i).supp ω
      ((hw i).trans_ne (ENNReal.natCast_ne_top _))).integrableOn
  have hj (i) : IntegrableOn (fun p => (w i).weight (c.kernel l u) (ω,p))
      (before t) (intensity a) :=
    (section_int ((w i).weight_simple (c.kernel_pred l hu) (c.kernel_le hb)) ω).integrableOn
  have he (p) : (1+c.field l u (ω,p)) • H (ω,p) =
      ∑ i, (w i).weight (c.kernel l u) (ω,p) • v i := by
    unfold H Test.elementary
    rw [Finset.smul_sum]
    simp only [Test.weight,c.kernel_exp hb,mul_smul]
  simp_rw [he]
  unfold H Test.elementary
  rw [integral_finsetSum _ (fun i _ => (hi i).smul_const (v i)),
    integral_finsetSum _ (fun i _ => (hj i).smul_const (v i)),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const,integral_smul_const,← sub_smul]
  rfl

end Unified.Local16.Control
