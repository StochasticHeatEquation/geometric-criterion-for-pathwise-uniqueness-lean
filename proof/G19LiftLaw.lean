import G19TwoDrivers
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

def joinSample (Y : Ω → E) (Z : Ω → T) (w : Ω) := (Y w,Z w)

theorem comap_kernel_law (R : Measure Ω) [IsFiniteMeasure R] (h : Measurable Y)
    (K : Kernel E T) [IsMarkovKernel K] :
    (R ⊗ₘ K.comap Y h).map (Prod.map Y id) = R.map Y ⊗ₘ K := by
  ext1 s hs
  rw [Measure.map_apply (h.prodMap measurable_id) hs,Measure.compProd_apply
    ((h.prodMap measurable_id) hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) h]
  rfl

theorem restrict_kernel_law (R : Measure Ω) [IsFiniteMeasure R] (K : Kernel Ω T)
    [IsMarkovKernel K] {A : Set Ω} (hA : MeasurableSet A) :
    (R ⊗ₘ K).restrict (Prod.fst ⁻¹' A) = R.restrict A ⊗ₘ K := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.restrict_apply (hs.prod ht),← prod_univ,prod_inter_prod,inter_univ,
    Measure.compProd_apply_prod (hs.inter hA) ht,Measure.compProd_apply_prod hs ht,
    Measure.restrict_restrict hs]

theorem completed_map {R : Measure Ω} (g : Ω → T) (hg : Measurable g) :
    R.completion.map (show NullMeasurableSpace Ω R → T from g) = R.map g := by
  ext1 s hs
  rw [Measure.map_apply (hg.nullMeasurable (μ:=R)).measurable' hs,Measure.map_apply hg hs]
  rfl

theorem completed_preserving (R : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω R) Ω _ m id R.completion R :=
  ⟨(measurable_id.nullMeasurable (μ:=R)).measurable',
    (completed_map id measurable_id).trans Measure.map_id⟩

variable [TopologicalSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [TopologicalSpace T] [BorelSpace T] [MetrizableSpace T] [SecondCountableTopology T]

theorem tight_constant [IsCompletelyPseudoMetrizableSpace E] (hy : Measurable Y) :
    TightRV (fun _ => P) (fun _ => Y) := by
  intro ε he
  obtain ⟨A,hA,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=P.map Y)) ε he
  refine ⟨A,hA,fun n => ?_⟩
  have h' := h (P.map Y) (mem_singleton _)
  rwa [Measure.map_apply hy hA.measurableSet.compl] at h'

theorem marginal_fixed (hy : Measurable Y) {ρ : Measure (E × T)} [IsProbabilityMeasure ρ]
    (h : TendstoInDistribution (fun n => joinSample Y (V n)) atTop id (fun _ => P) ρ) :
    ρ.fst = P.map Y := by
  have l := (h.continuous_comp continuous_fst).tendsto
  letI : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply hy MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have eq := tendsto_nhds_unique l
    (tendsto_const_nhds (x:=(P.map Y).toProbabilityMeasure))
  exact congrArg ProbabilityMeasure.toMeasure eq

theorem lifted_joint (hy : Measurable Y) (K : Kernel E T) [IsMarkovKernel K] :
    MeasurePreserving (Prod.map Y id) (P ⊗ₘ K.comap Y hy) (P.map Y ⊗ₘ K) :=
  ⟨hy.prodMap measurable_id,comap_kernel_law P hy K⟩

theorem extract_joint [IsCompletelyPseudoMetrizableSpace E] [Nonempty T]
    [StandardBorelSpace T] (hy : Measurable Y) (hv : ∀ n, Measurable (V n))
    (ht : TightRV (fun _ => P) V) :
    ∃ (k : ℕ → ℕ) (K : Kernel E T) (_ : IsMarkovKernel K), StrictMono k ∧
      TendstoInDistribution (fun n => joinSample Y (V (k n))) atTop id (fun _ => P)
        (P.map Y ⊗ₘ K) := by
  obtain ⟨ρ,k,hk,h⟩ := ((tight_constant hy).pair ht).subseq fun n => hy.prodMk (hv n)
  have he := marginal_fixed (V:=V ∘ k) hy h
  let K := (ρ : Measure (E × T)).condKernel
  have e : P.map Y ⊗ₘ K = ρ := by
    rw [← he,Measure.disintegrate]
  refine ⟨k,K,inferInstance,hk,h.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [show (Measure.map id (P.map Y ⊗ₘ K)).toProbabilityMeasure =
    (Measure.map id (ρ : Measure (E × T))).toProbabilityMeasure from
    ProbabilityMeasure.toMeasure_injective (congrArg (Measure.map id) e)]
  exact h.tendsto

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.joinSample
#print axioms SHEUnified.Group19.Triangle.joinSample
#check @SHEUnified.Group19.Triangle.comap_kernel_law
#print axioms SHEUnified.Group19.Triangle.comap_kernel_law
#check @SHEUnified.Group19.Triangle.restrict_kernel_law
#print axioms SHEUnified.Group19.Triangle.restrict_kernel_law
#check @SHEUnified.Group19.Triangle.completed_map
#print axioms SHEUnified.Group19.Triangle.completed_map
#check @SHEUnified.Group19.Triangle.completed_preserving
#print axioms SHEUnified.Group19.Triangle.completed_preserving
#check @SHEUnified.Group19.Triangle.tight_constant
#print axioms SHEUnified.Group19.Triangle.tight_constant
#check @SHEUnified.Group19.Triangle.marginal_fixed
#print axioms SHEUnified.Group19.Triangle.marginal_fixed
#check @SHEUnified.Group19.Triangle.lifted_joint
#print axioms SHEUnified.Group19.Triangle.lifted_joint
#check @SHEUnified.Group19.Triangle.extract_joint
#print axioms SHEUnified.Group19.Triangle.extract_joint

