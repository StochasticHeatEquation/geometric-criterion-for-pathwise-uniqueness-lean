import Unified.DotTakeover.B31.HistoryWhiteRead

/-! Simultaneous event comparison and gluing of actual fibre laws.
No standard Borel or countability hypothesis is needed on the space of
full paths and full drivers. Only the auxiliary record is disintegrated.
One event may use a countable union of null sets; the good histories
are fixed before picking the event. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


theorem full_set {B : Type*} [MeasurableSpace B] {μ : Measure B}
    {p : B → Prop} (h : ∀ᵐ b ∂μ, p b) :
    ∃ S : Set B, MeasurableSet S ∧ (∀ᵐ b ∂μ, b ∈ S) ∧ ∀ b : ↥S, p b.val := by
  obtain ⟨N,hn,hN,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨Nᶜ,hN.compl,measure_eq_zero_iff_ae_notMem.mp h0,
    fun b => of_not_not fun hh => b.property (hn hh)⟩

variable {Ω B E U : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace U]
    {L : Ω → B} {P : Measure Ω} {X : Ω → U} {R : Ω → E}
    {S : Set B} {Δ : ↥S → Type*} [m' : ∀ i, MeasurableSpace (Δ i)]
    {Q : ∀ i, Measure (Δ i)} {Y : ∀ i, Δ i → U} {Z : ∀ i, Δ i → E}

@[instance_reducible] def compared (P : Measure Ω) (X : Ω → U) (R : Ω → E)
    (Q : ∀ i, Measure (Δ i)) (Y : ∀ i, Δ i → U) (Z : ∀ i, Δ i → E) :
    MeasurableSpace U where
  MeasurableSet' A := ∃ T : Set E, MeasurableSet T ∧
    X ⁻¹' A =ᵐ[P] R ⁻¹' T ∧ ∀ i, Y i ⁻¹' A =ᵐ[Q i] Z i ⁻¹' T
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by simp,by simp⟩
  measurableSet_compl := by
    rintro A ⟨T,hT,h,h'⟩
    exact ⟨Tᶜ,hT.compl,h.compl,fun i => (h' i).compl⟩
  measurableSet_iUnion := by
    intro A h
    choose T ht he he' using h
    refine ⟨⋃ n, T n,MeasurableSet.iUnion ht,?_,?_⟩
    · rw [preimage_iUnion,preimage_iUnion]
      filter_upwards [ae_all_iff.mpr he] with ω hw
      exact mem_iUnion.trans ((exists_congr hw).trans mem_iUnion.symm)
    intro i
    rw [preimage_iUnion,preimage_iUnion]
    filter_upwards [ae_all_iff.mpr fun n => he' n i] with ω hw
    exact mem_iUnion.trans ((exists_congr hw).trans mem_iUnion.symm)

theorem glue [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    (H : Kernel B E)
    (hH : ∀ (C : Set B) (T : Set E), MeasurableSet C → MeasurableSet T →
      (∫⁻ b in C, H b T ∂P.map L) = P (L ⁻¹' C ∩ R ⁻¹' T))
    (hS : MeasurableSet S) (hfull : ∀ᵐ b ∂P.map L, b ∈ S)
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i))
    (hZ : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, (Q i).map (Z i) = H i.val)
    (hc : (inferInstance : MeasurableSpace U) ≤ compared P X R Q Y Z) :
    ∃ K : Kernel B U, IsMarkovKernel K ∧
      (∀ (C : Set B) (A : Set U), MeasurableSet C → MeasurableSet A →
        P (L ⁻¹' C ∩ X ⁻¹' A) = ∫⁻ b in C, K b A ∂P.map L) ∧
      ∀ i : ↥S, (Q i).map (Y i) = K i.val := by
  let μ := fun i => (Q i).map (Y i)
  have event {A : Set U} (hA : MeasurableSet A) :
      ∃ T : Set E, MeasurableSet T ∧ X ⁻¹' A =ᵐ[P] R ⁻¹' T ∧
        ∀ i, μ i A = H i.val T := by
    obtain ⟨T,hT,he,h⟩ := hc A hA
    refine ⟨T,hT,he,fun i => ?_⟩
    unfold μ
    rw [← hlaw i,Measure.map_apply (hY i) hA,Measure.map_apply (hZ i) hT]
    exact measure_congr (h i)
  have hμ : Measurable μ := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    obtain ⟨T,hT,_,he⟩ := event hA
    simp_rw [he]
    exact ((H).measurable_coe hT).comp measurable_subtypeVal
  let v := (Subtype.val : ↥S → B)
  let K : Kernel B U := ⟨Function.extend v μ (fun _ => P.map X),
    (MeasurableEmbedding.subtypeVal hS).measurable_extend hμ measurable_const⟩
  have hK (i : ↥S) : K i.val = μ i :=
    (show Function.Injective v from Subtype.val_injective).extend_apply μ (fun _ => P.map X) i
  have hk : IsMarkovKernel K := by
    constructor
    intro b
    by_cases hb : ∃ i, v i = b
    · obtain ⟨i,rfl⟩ := hb
      change IsProbabilityMeasure (K i.val)
      rw [hK]
      exact (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).mpr inferInstance
    have he : K b = P.map X := Function.extend_apply' μ (fun _ => P.map X) _ hb
    rw [he]
    exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  refine ⟨K,hk,?_,fun i => (hK i).symm⟩
  intro C A hC hA
  obtain ⟨T,hT,he,ht⟩ := event hA
  have he' : (fun b => K b A) =ᵐ[P.map L] (fun b => H b T) := by
    filter_upwards [hfull] with b hb
    exact (congrArg (fun n : Measure U => n A) (hK ⟨b,hb⟩)).trans (ht ⟨b,hb⟩)
  rw [lintegral_congr_ae (ae_restrict_of_ae he'),hH C T hC hT]
  exact measure_congr (he.mono fun ω hw => and_congr Iff.rfl hw)

theorem assemble [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    [StandardBorelSpace E] [Nonempty E]
    (hL : Measurable L) (hS : MeasurableSet S) (hfull : ∀ᵐ b ∂P.map L, b ∈ S)
    (hX : Measurable X) (hR : Measurable R) (hY : ∀ i, Measurable (Y i))
    (hZ : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, (Q i).map (Z i) = condDistrib R L P i.val)
    (hc : (inferInstance : MeasurableSpace U) ≤ compared P X R Q Y Z) :
    ∃ K : Kernel B U, IsMarkovKernel K ∧ HasCondDistrib X L K P ∧
      ∀ i : ↥S, (Q i).map (Y i) = K i.val := by
  have hH (C : Set B) (T : Set E) (hC : MeasurableSet C) (hT : MeasurableSet T) :
      (∫⁻ b in C, condDistrib R L P b T ∂P.map L) = P (L ⁻¹' C ∩ R ⁻¹' T) := by
    rw [setLIntegral_map hC (Kernel.measurable_coe _ hT) hL,
      setLIntegral_preimage_condDistrib hL hR.aemeasurable hT hC]
  obtain ⟨K,hK,he,hs⟩ := glue (condDistrib R L P) hH hS hfull hX hY hZ hlaw hc
  letI : IsMarkovKernel K := hK
  refine ⟨K,hK,⟨(hL.prodMk hX).aemeasurable,?_⟩,hs⟩
  apply Measure.ext_prod
  intro C A hC hA
  rw [Measure.map_apply (hL.prodMk hX) (hC.prod hA),Measure.compProd_apply_prod hC hA]
  exact he C A hC hA

end Decode
end SHEUnified.Group11.Fibre
