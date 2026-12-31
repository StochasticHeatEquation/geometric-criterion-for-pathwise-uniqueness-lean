import Unified.Local16.Elementary

/-! The factor 3/2 in the elementary Hilbert noise estimate is uniform
in the tilt, the horizon and the predictable partition. -/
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

theorem energy_expectation (w : ι → Test a F) (v : ι → E)
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0))
    {g : Ω × Point → ℝ} (hg : MarkedPredictable F g) (hb' : ∀ z, |g z| ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) (Q : Measure Ω) [IsFiniteMeasure Q] (B : Set Ω) :
    let A := fun i => (w i).charge g
    let U := fun ω => ∫ p in before t \ before s,
      Real.exp (-g (ω,p)) * ‖Test.elementary w v (ω,p)‖^2 ∂intensity a
    IntegrableOn U B Q ∧
    (∫ ω in B, U ω ∂Q) = ∑ i, ‖v i‖^2 * ∫ ω in B, A i t ω - A i s ω ∂Q := by
  intro A U
  have hi (i r) : Integrable (A i r) Q :=
    (w i).section_integrable ((w i).weight_simple hg hb').pred.measurable
      ((w i).weight_bound hb') ((w i).weight_support _) r Q
  let Y := fun i ω => ‖v i‖^2 * (A i t ω - A i s ω)
  have hj (i) : IntegrableOn (Y i) B Q :=
    (((hi i t).sub (hi i s)).const_mul _).integrableOn
  have he : U = fun ω => ∑ i, Y i ω :=
    funext fun ω => (Test.elementary_energy w v h hg hb' hst ω).2
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem hilbert_rate (w : ι → Test a F) (v : ι → E)
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0))
    {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    let Q := c.law D hl hu hb T
    let L := fun i => (w i).noise D (c.kernel l u)
    let J := fun ω => ∑ i, (L i t ω - L i s ω) • v i
    let H := Test.elementary w v
    let V := before t \ before s
    IntegrableOn (fun ω => ‖J ω‖^2) B Q ∧
      (∫ ω in B, ‖J ω‖^2 ∂Q) =
        (∫ ω in B, ∫ p in V, (1+c.field l u (ω,p))*‖H (ω,p)‖^2 ∂intensity a ∂Q) ∧
      (∫ ω in B, ‖J ω‖^2 ∂Q) ≤
        3/2 * ∫ ω in B, ∫ p in V, ‖H (ω,p)‖^2 ∂intensity a ∂Q := by
  intro Q L J H V
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  have hp := c.kernel_pred l hu
  have hk := c.kernel_le hb
  have hz : MarkedPredictable F (fun _ : Ω × Point => (0:ℝ)) := measurable_const
  have hz' : ∀ _ : Ω × Point, |(0:ℝ)| ≤ 1 := by simp
  have ha := energy_expectation w v h hp hk hst Q B
  have hd := energy_expectation w v h hz hz' hst Q B
  simp only [neg_zero,Real.exp_zero,one_mul] at hd
  obtain ⟨hi,he⟩ := c.count_hilbert D hl hu hb w v h hst ht hB
  refine ⟨hi,?_,?_⟩
  · simpa only [c.kernel_exp hb] using he.trans ha.2.symm
  · rw [he,← ha.2,← integral_const_mul]
    refine integral_mono ha.1 (hd.1.const_mul _) fun ω => ?_
    rw [← integral_const_mul]
    have h₁ := (Test.elementary_energy w v h hp hk hst ω).1
    have h₂ := (Test.elementary_energy w v h hz hz' hst ω).1
    simp only [neg_zero,Real.exp_zero,one_mul] at h₂
    refine integral_mono h₁.integrableOn (h₂.integrableOn.const_mul _) fun p => ?_
    simp only [c.kernel_exp hb]
    exact mul_le_mul_of_nonneg_right (by linarith [(le_abs_self _).trans (hb (ω,p))]) (sq_nonneg _)

end Unified.Local16.Control
