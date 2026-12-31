import Actual.Attach
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open TopologicalSpace ProbabilityTheory
variable {U E : Type*} [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] {G : Ω → U}

/-- Joint convergence with every event on the original sample space.
This property will carry all future counts without requiring the space of
original outcomes to be standard Borel. -/
def Relative (P : Measure Ω) (X : ℕ → Ω → E) (Q : Measure (Ω × E)) : Prop :=
  ∀ A, MeasurableSet A → ∀ f : E →ᵇ ℝ,
    Tendsto (fun n => ∫ ω in A, f (X n ω) ∂P) atTop
      (𝓝 (∫ z in Prod.fst ⁻¹' A, f z.2 ∂Q))

omit [MetrizableSpace E] in
theorem relative_limit (hg : Measurable G) {x : ℕ → U → E} (hx : ∀ n, Measurable (x n))
    {ν : Measure (U × E)} [IsProbabilityMeasure ν] (K : Kernel U E) [IsMarkovKernel K]
    (he : (P.map G).compProd K = ν)
    (law : TendstoInDistribution (fun n ω => (G ω,x n (G ω))) atTop id (fun _ => P) ν) :
    Relative P (fun n => x n ∘ G) (Attached P hg K) := by
  intro A ha f
  rw [attached_integral hg K f ha]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,hh⟩ := event_weight P hg ha (by positivity : 0 < (ε/3)/(‖f‖+1))
  have hb : (ε/3)/(‖f‖+1) * ‖f‖ ≤ ε/3 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show ‖f‖ ≤ ‖f‖+1 by linarith)
      (by positivity : 0 ≤ (ε/3)/(‖f‖+1)))
    rw [div_mul_cancel₀ _ (by positivity)]
  have h₀ := (hh _ (meanTest_meas K f) _ (norm_nonneg _) (meanTest_bound K f)).trans hb
  have ht := weak_test law h f
  rw [disintegrate_test hg K he h f] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ (by positivity : 0 < ε/3)] with n hn
  have h₁ := (hh _ (f.continuous.measurable.comp (hx n)) _ (norm_nonneg _)
    (fun u => f.norm_coe_le_norm (x n u))).trans hb
  rw [Real.dist_eq] at hn ⊢
  simp only [Function.comp_apply] at h₁ ⊢
  exact abs_lt.mpr (by
    have h₀' := abs_le.mp h₀
    have h₁' := abs_le.mp h₁
    have hn' := abs_lt.mp hn
    constructor <;> linarith only [h₀'.1,h₀'.2,h₁'.1,h₁'.2,hn'.1,hn'.2,hε])

omit [SecondCountableTopology U] [MetrizableSpace E] in
theorem joint_first (hg : Measurable G) {X : ℕ → Ω → E}
    {ν : Measure (U × E)} [IsProbabilityMeasure ν]
    (law : TendstoInDistribution (fun n ω => (G ω,X n ω)) atTop id (fun _ => P) ν) :
    ν.fst = P.map G := by
  have : IsProbabilityMeasure (P.map G) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have h₁ := (law.continuous_comp continuous_fst).tendsto
  have he := tendsto_nhds_unique h₁ (tendsto_const_nhds (x:=(P.map G).toProbabilityMeasure))
  exact congrArg ProbabilityMeasure.toMeasure he

theorem fixed_tight [IsCompletelyMetrizableSpace U] (P : Measure Ω) [IsProbabilityMeasure P]
    (hg : Measurable G) : TightRV (fun _ => P) (fun _ => G) := by
  intro ε hε
  have : IsProbabilityMeasure (P.map G) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=P.map G)) ε hε
  have hs := hb (P.map G) (mem_singleton _)
  rw [Measure.map_apply hg hK.measurableSet.compl] at hs
  exact ⟨K,hK,fun _ => hs⟩

theorem relative_subseq [IsCompletelyMetrizableSpace U] [StandardBorelSpace E] [Nonempty E]
    (hg : Measurable G) {x : ℕ → U → E} (hx : ∀ n, Measurable (x n))
    (ht : TightRV (fun _ => P) (fun n => x n ∘ G)) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × E)) (_ : IsProbabilityMeasure Q), StrictMono φ ∧
      Q.map Prod.fst = P ∧ Relative P (fun n => x (φ n) ∘ G) Q ∧
      TendstoInDistribution (fun n ω => (G ω, x (φ n) (G ω))) atTop
        (fun z => (G z.1,z.2)) (fun _ => P) Q := by
  obtain ⟨ν,φ,hφ,law⟩ := ((fixed_tight P hg).pair ht).subseq
    (fun n => hg.prodMk ((hx n).comp hg))
  let K := (ν : Measure (U × E)).condKernel
  have he : (P.map G).compProd K = ν := by
    rw [← joint_first hg law]
    exact Measure.disintegrate _ _
  let Q := Attached P hg K
  refine ⟨φ,Q,inferInstance,hφ,attached_fst hg K,
    relative_limit hg (x:=fun n => x (φ n)) (fun n => hx (φ n)) K he law,
    law.forall_aemeasurable,((hg.comp measurable_fst).prodMk measurable_snd).aemeasurable,?_⟩
  have heq : (Q.map (fun p => (G p.1,p.2))).toProbabilityMeasure =
      ((ν : Measure (U × E)).map id).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (((attached_map hg K).trans he).trans Measure.map_id.symm)
  rw [heq]
  exact law.tendsto

end SHEClosed.Actual.Tight
