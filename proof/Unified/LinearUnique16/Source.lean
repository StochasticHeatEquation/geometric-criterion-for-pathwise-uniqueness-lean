import Unified.LinearUnique16.Grid
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

variable {a : ℝ≥0} {r : ℕ → ℝ≥0} {Q : Rows A}

lemma source_split (hd : KernelDom Q) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (ρ : Measure (ℝ≥0 × ℝ)) [IsFiniteMeasure ρ] (hat : a ≤ t) :
    (∫ q in Iic t ×ˢ D, propTest D Q f t q.1 q.2 ∂ρ) =
    (∫ q in Iic a ×ˢ D, propTest D Q f t q.1 q.2 ∂ρ) +
    ∫ q in Ioc a t ×ˢ D, propTest D Q f t q.1 q.2 ∂ρ := by
  have hu : Iic t ×ˢ D = Iic a ×ˢ D ∪ Ioc a t ×ˢ D := by
    ext q
    simp only [mem_prod,mem_union,mem_Iic,mem_Ioc]
    grind
  have hdj : Disjoint (Iic a ×ˢ D) (Ioc a t ×ˢ D) :=
    disjoint_left.mpr fun _ h k => (not_lt.mpr h.1) k.1.1
  have hi : Integrable (fun q : ℝ≥0 × ℝ => propTest D Q f t q.1 q.2) ρ :=
    (integrable_const M).mono' (test_meas Q hf t D).aestronglyMeasurable
       (ae_of_all _ fun q => test_bound hd hD hm t q.1 q.2)
  rw [hu,setIntegral_union hdj (measurableSet_Ioc.prod hD) hi.integrableOn hi.integrableOn]

lemma source_late (hd : KernelDom Q) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (ρ : Measure (ℝ≥0 × ℝ)) [IsFiniteMeasure ρ] (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => ∫ q in Ioc a (r n) ×ˢ D, propTest D Q f (r n) q.1 q.2 ∂ρ)
      atTop (𝓝 0) := by
  let J n := (Ioc a (r n) ×ˢ D).indicator (Function.uncurry (propTest D Q f (r n)))
  have hJ (n) : Measurable (J n) :=
    (test_meas Q hf _ D).indicator (measurableSet_Ioc.prod hD)
  have hb (n) (q : ℝ≥0 × ℝ) : ‖J n q‖ ≤ M := by
    by_cases h : q ∈ Ioc a (r n) ×ˢ D
    · simp only [J,indicator_of_mem h]
      exact test_bound hd hD hm _ _ _
    · simp only [J,indicator_of_notMem h,norm_zero]
      exact (norm_nonneg _).trans (hm 0)
  have hl (q : ℝ≥0 × ℝ) : Tendsto (fun n => J n q) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : a < q.1
    · filter_upwards [hr.eventually (gt_mem_nhds h)] with n hn
      exact (indicator_of_notMem (s:=Ioc a (r n) ×ˢ D) (a:=q)
        (fun k => (not_le.mpr hn) k.1.2) _).symm
    · exact Eventually.of_forall fun n =>
        (indicator_of_notMem (s:=Ioc a (r n) ×ˢ D) (a:=q) (fun k => h k.1.1) _).symm
  have hh := tendsto_integral_of_dominated_convergence (μ:=ρ) (F:=J) (f:=fun _ => 0)
    (fun _ => M) (fun n => (hJ n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa only [J,integral_indicator (measurableSet_Ioc.prod hD),integral_zero,
    Function.uncurry] using hh

lemma source_gap (hd : KernelDom Q) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (ρ ρ' : Measure (ℝ≥0 × ℝ)) [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    (he : ρ.restrict (Iic a ×ˢ D) = ρ'.restrict (Iic a ×ˢ D))
    (ht : ∀ n, a ≤ r n) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => (∫ q in Iic (r n) ×ˢ D, propTest D Q f (r n) q.1 q.2 ∂ρ) -
       ∫ q in Iic (r n) ×ˢ D, propTest D Q f (r n) q.1 q.2 ∂ρ') atTop (𝓝 0) := by
  have h := (source_late hd hD hf hm ρ hr).sub (source_late hd hD hf hm ρ' hr)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [source_split hd hD hf hm ρ (ht n),source_split hd hD hf hm ρ' (ht n),he,
    add_sub_add_left_eq_sub]

end Unified.LinearInputs16.Unique
