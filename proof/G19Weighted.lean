import G19LiftLaw
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open TopologicalSpace
open scoped ProbabilityTheory
variable {Ω Λ E T : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Y : Ω → E} {V : ℕ → Ω → T} {Z : Λ → T} {p : Λ → Ω}

variable [TopologicalSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [TopologicalSpace T] [BorelSpace T] [MetrizableSpace T] [SecondCountableTopology T]

variable {ρ : Measure (E × T)} [IsFiniteMeasure ρ] {ν : Measure E} [IsFiniteMeasure ν]
  {f : E → ℝ}
theorem cost_integrable (hm : ρ.fst = ν) (hf : Integrable f ν) (g : T →ᵇ ℝ) :
    Integrable (fun z => f z.1 * g z.2) ρ := by
  have hp : MeasurePreserving Prod.fst ρ ν := ⟨measurable_fst,hm⟩
  exact (hp.integrable_comp_of_integrable hf).mul_bdd
    (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => g.norm_coe_le_norm z.2)

theorem cost_change (hm : ρ.fst = ν) (hf : Integrable f ν) (g : T →ᵇ ℝ)
    (b : E →ᵇ ℝ) :
    dist (∫ z, f z.1 * g z.2 ∂ρ) (∫ z, b z.1 * g z.2 ∂ρ) ≤
      (∫ y, ‖f y - b y‖ ∂ν) * ‖g‖ := by
  have hp : MeasurePreserving Prod.fst ρ ν := ⟨measurable_fst,hm⟩
  have hi : Integrable (fun y => ‖f y - b y‖) ν := (hf.sub (b.integrable ν)).norm
  have he : (∫ y, ‖f y - b y‖ ∂ν) = ∫ z, ‖f z.1 - b z.1‖ ∂ρ := by
    rw [← hp.map_eq] at hi ⊢
    exact integral_map hp.measurable.aemeasurable hi.aestronglyMeasurable
  rw [dist_eq_norm,← integral_sub (cost_integrable hm hf g) (cost_integrable hm (b.integrable ν) g),
    he,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hp.integrable_comp_of_integrable hi).mul_const ‖g‖) ?_
  filter_upwards with z
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)

theorem weighted_limit (hy : Measurable Y) (hv : ∀ n, Measurable (V n))
    {K : Kernel E T} [IsMarkovKernel K]
    (h : TendstoInDistribution (fun n => joinSample Y (V n)) atTop id (fun _ => P)
      (P.map Y ⊗ₘ K)) (hf : Integrable f (P.map Y)) (g : T →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, f z.1 * g z.2 ∂P.map (joinSample Y (V n))) atTop
      (𝓝 (∫ z, f z.1 * g z.2 ∂P.map Y ⊗ₘ K)) := by
  let R := P.map Y ⊗ₘ K
  have he : R.fst = P.map Y := Measure.fst_compProd _ _
  have hn (n) : (P.map (joinSample Y (V n))).fst = P.map Y :=
    Measure.fst_map_prodMk₀ hy.aemeasurable (hv n).aemeasurable
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : 0 < ‖g‖ + 1 := by positivity
  obtain ⟨b,hb,_⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 3 / (‖g‖ + 1) by positivity)
  have hb' : (∫ y, ‖f y - b y‖ ∂P.map Y) * ‖g‖ ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left (show ‖g‖ ≤ ‖g‖ + 1 by linarith)
      (show 0 ≤ ∫ y, ‖f y - b y‖ ∂P.map Y from integral_nonneg fun _ => norm_nonneg _)).trans
        ((le_div_iff₀ hc).mp hb)
  let c : E × T →ᵇ ℝ :=
    (b.compContinuous ⟨Prod.fst,continuous_fst⟩) * (g.compContinuous ⟨Prod.snd,continuous_snd⟩)
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto c
  change Tendsto (fun n => ∫ z, b z.1 * g z.2 ∂P.map (joinSample Y (V n))) atTop
      (𝓝 (∫ z, b z.1 * g z.2 ∂R.map id)) at l
  rw [Measure.map_id] at l
  filter_upwards [Metric.tendsto_nhds.mp l (ε/3) (by positivity)] with n hn'
  have a := (cost_change (hn n) hf g b).trans hb'
  have d := (cost_change he hf g b).trans hb'
  refine lt_of_le_of_lt (dist_triangle _ (∫ z, b z.1 * g z.2 ∂P.map (joinSample Y (V n))) _) ?_
  rw [dist_comm] at d
  refine lt_of_le_of_lt (add_le_add a (dist_triangle _ (∫ z, b z.1 * g z.2 ∂R) _)) ?_
  change ε / 3 + (dist _ _ + dist _ (∫ z, f z.1 * g z.2 ∂R)) < ε
  linarith

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.cost_integrable
#print axioms SHEUnified.Group19.Triangle.cost_integrable
#check @SHEUnified.Group19.Triangle.cost_change
#print axioms SHEUnified.Group19.Triangle.cost_change
#check @SHEUnified.Group19.Triangle.weighted_limit
#print axioms SHEUnified.Group19.Triangle.weighted_limit

