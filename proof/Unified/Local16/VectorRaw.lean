import Unified.Local16.VectorLimit

/-! Pathwise convergence of finite compensated integrals under an
absolute-integrability assumption on each measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

omit [CompleteSpace E] in
theorem raw_limit (a : Index) (hm : Measurable H) (ω : Ω) (N : Measure Point)
    {b : Point → ℝ} (hb : Measurable b) (hi : Integrable (fun p => b p • H (ω,p)) N) :
    Tendsto (fun n => ∫ p, b p • grid a H n (ω,p) ∂N) atTop
      (𝓝 (∫ p, b p • H (ω,p) ∂N)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (hb.smul ((grid_meas a hm n).comp
      (measurable_prodMk_left (x := ω)))).aestronglyMeasurable) (hi.norm.add hi.norm)
    (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · simp only [Pi.add_apply,norm_smul,← mul_add]
    exact mul_le_mul_of_nonneg_left (grid_bound a H n (ω,p)) (norm_nonneg _)
  · exact tendsto_const_nhds.smul (grid_limit a H (ω,p))

def compensated (a : Index) (N : Ω → Measure Point) (b : Ω × Point → ℝ)
    (H : Ω × Point → E) (t : ℝ≥0) (ω : Ω) :=
  (∫ p in before t, H (ω,p) ∂N ω) -
    ∫ p in before t, b (ω,p) • H (ω,p) ∂intensity a

omit [CompleteSpace E] in
theorem compensated_limit {N : Ω → Measure Point} {b : Ω × Point → ℝ} {ω : Ω} {T : ℝ≥0}
    (hm : Measurable H) (hb : Measurable b)
    (hi : IntegrableOn (fun p => H (ω,p)) (before T) (N ω))
    (hj : IntegrableOn (fun p => b (ω,p) • H (ω,p)) (before T) (intensity a))
    {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n => compensated a N b (grid a H n) t ω) atTop
      (𝓝 (compensated a N b H t ω)) := by
  have hs : before t ⊆ before T := fun _ hp => le_trans hp ht
  have hu : IntegrableOn (fun p => (1:ℝ) • H (ω,p)) (before t) (N ω) := by
    simpa using hi.mono_set hs
  have he := raw_limit a hm ω _ measurable_const hu
  simp only [one_smul] at he
  exact he.sub (raw_limit a hm ω _ (hb.comp (measurable_prodMk_left (x := ω))) (hj.mono_set hs))

end Unified.Local16.Vector
