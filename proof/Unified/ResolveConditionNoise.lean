import Unified.ResolveConditionSpace

/-! Both noise observations restrict literally to the conditioning event. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : Set Ω} {a : Index}
    (W : WhiteNoise P F) (D : MarkedPRM a P F) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)

theorem condition_white_law {n : ℕ} (A : Fin n → NoiseSet) (c : Fin n → ℝ) :
    (conditioned hB hp).map (fun ω => ∑ i, c i * W.value (A i) ω.val) =
      P.map (fun ω => ∑ i, c i * W.value (A i) ω) := by
  let Y := fun ω => ∑ i, c i * W.value (box 0 (A i)) ω
  have he : (fun ω => ∑ i, c i * W.value (A i) ω) =ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr fun i => white_box_zero W (A i)] with ω hw
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hw i)
  have hm : Measurable Y :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
  have hf : Measurable[futureNoise W.value 0] Y := by
    let : MeasurableSpace Ω := futureNoise W.value 0
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.mul measurable_const
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun D : laterBox 0 => MeasurableSpace.comap (W.value D.val) inferInstance)
      ⟨_,box_after 0 (A i)⟩
  have hq : (fun ω : B => ∑ i, c i * W.value (A i) ω.val) =ᵐ[conditioned hB hp]
      (fun ω => Y ω.val) := conditioned_ae hB hp he
  rw [Measure.map_congr hq,Measure.map_congr he]
  exact conditioned_law hB hp hm (indep_of_indep_of_le (W.future 0) le_rfl hf.comap_le)

def conditionWhite : WhiteNoise (conditioned hB hp) (conditionedFiltration hB) where
  value A ω := W.value A ω.val
  measurable A := (W.measurable A).comp measurable_subtypeVal
  past t A hA := (W.past t A hA).comp (conditioned_subtype hB t)
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n A c
    exact ⟨v,hv,(condition_white_law W hB hp A c).trans he⟩
  future t := by
    have hi := conditioned_indep hB hp
      (iSup_le fun A : laterBox t => (W.measurable A.val).comap_le) (W.future t)
    unfold futureNoise at *
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at hi
    exact hi

theorem condition_profile {ι : Type*} [Countable ι] (A : ι → Window a) :
    (conditioned hB hp).map (profile (fun S ω => D.count S ω.val) A) =
      P.map (profile D.count A) := by
  let X := profile D.count (fun i => window 0 (A i))
  have hm : Measurable X := measurable_pi_iff.mpr fun i => D.measurable _
  have he : profile D.count A =ᵐ[P] X := by
    filter_upwards [ae_all_iff.mpr fun i => count_delete_zero D (A i)] with ω hω
    exact funext hω
  have hq : profile (fun S (ω : B) => D.count S ω.val) A =ᵐ[conditioned hB hp]
      (fun ω => X ω.val) := conditioned_ae hB hp he
  exact (Measure.map_congr hq).trans
    ((conditioned_law hB hp hm (counts_after_zero D A)).trans (Measure.map_congr he.symm))

theorem condition_count (A : Window a) :
    (conditioned hB hp).map (fun ω => D.count A ω.val) = P.map (D.count A) := by
  have he := condition_profile D hB hp (fun _ : Unit => A)
  have hm : Measurable (profile D.count (fun _ : Unit => A)) :=
    measurable_pi_iff.mpr fun _ => D.measurable A
  have hh := congrArg (Measure.map (fun f : Unit → ℕ => f ())) he
  erw [Measure.map_map (measurable_pi_apply ()) (hm.comp measurable_subtypeVal),
    Measure.map_map (measurable_pi_apply ()) hm] at hh
  exact hh

def conditionPRM : MarkedPRM a (conditioned hB hp) (conditionedFiltration hB) where
  N ω := D.N ω.val
  eval A hA := (D.eval A hA).comp measurable_subtypeVal
  count A ω := D.count A ω.val
  measurable A := (D.measurable A).comp measurable_subtypeVal
  version A := conditioned_ae hB hp (D.version A)
  law A := (condition_count D hB hp A).trans (D.law A)
  disjoint n A hd := by
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((D.measurable (A i)).comp measurable_subtypeVal).aemeasurable)).mpr
    simp only [Function.comp_def,condition_count D hB hp]
    rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable)]
    exact condition_profile D hB hp A
  past t A hA := (D.past t A hA).comp (conditioned_subtype hB t)
  future t := by
    have hi := conditioned_indep hB hp (futureCounts_le D t) (D.future t)
    unfold futureCounts at *
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at hi
    exact hi

end Unified.Shift
