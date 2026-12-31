import Unified.BiasedShift.Restore

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.BiasedShift
open Unified.Local16 Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {α : ℝ} {r s δ : ℝ≥0}

def segmentDomain (r s δ : ℝ≥0) : Set (ℝ≥0 × Ω) :=
  Ioc r (time r s δ) ×ˢ univ

theorem segmentDomain_meas :
    MeasurableSet[F.predictable] (segmentDomain (Ω:=Ω) r s δ) := by
  have he : segmentDomain (Ω:=Ω) r s δ =
      (Ioi r ×ˢ (univ:Set Ω)) \ (Ioi (time r s δ) ×ˢ (univ:Set Ω)) := by
    ext z
    simp [segmentDomain,not_lt]
  rw [he]
  exact (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=r) MeasurableSet.univ).diff
    (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=time r s δ) MeasurableSet.univ)

theorem backTime_predictable (hs : 0 < s) :
    @Measurable (segmentDomain (Ω:=Ω) r s δ) (ℝ≥0 × Ω)
      (MeasurableSpace.comap Subtype.val F.predictable) (segment F r s).predictable
      (fun z => ((z.val.1-r)/s,z.val.2)) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply measurable_generateFrom
  rintro _ (⟨A,hA,rfl⟩|⟨t,A,hA,rfl⟩)
  · have he : (fun z : segmentDomain (Ω:=Ω) r s δ => ((z.val.1-r)/s,z.val.2)) ⁻¹'
        ({⊥} ×ˢ A) = ∅ := by
      ext z
      have hz : r < z.val.1 := z.property.1.1
      have hp : 0 < (z.val.1-r)/s := div_pos (tsub_pos_of_lt hz) hs
      simp [hp.ne']
    rw [he]
    exact MeasurableSet.empty
  · have he : (fun z : segmentDomain (Ω:=Ω) r s δ => ((z.val.1-r)/s,z.val.2)) ⁻¹'
        (Ioi t ×ˢ A) = Subtype.val ⁻¹' (Ioi (time r s t) ×ˢ A) := by
      ext z
      have hz : r ≤ z.val.1 := z.property.1.1.le
      obtain ⟨v,he⟩ := covered hs hz
      have hinv : (time r s v-r)/s=v := by rw [time,add_tsub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
      simp only [mem_preimage,mem_prod,mem_Ioi,← he,hinv,(time_strict r hs).lt_iff_lt]
    rw [he]
    exact measurable_subtypeVal (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=time r s t) hA)

theorem restoreV_pred (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → E}
    (hH : Unified.Tail.Pred (segment F r s) H) :
    Unified.Tail.Pred F (restoreV r s δ α H) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let S := segmentDomain (Ω:=Ω) r s δ
  let e : S × ℝ → (ℝ≥0 × Ω) × ℝ := Prod.map Subtype.val id
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtypeVal (segmentDomain_meas (F:=F) (r:=r) (s:=s) (δ:=δ))).prodMap .id
  let g : S × ℝ → E := fun z => ((s:ℝ)^(ν α))⁻¹ • H ((z.1.val.1-r)/s) z.1.val.2 (back s z.2)
  have hb : Measurable (back s) := by unfold back; fun_prop
  have hg : Measurable g := (Measurable.comp hH ((backTime_predictable (F:=F) (r:=r) (δ:=δ) hs).prodMap hb)).const_smul _
  have hm := he.measurable_extend hg (g':=fun _ => (0:E)) measurable_const
  unfold Unified.Tail.Pred
  convert hm using 1
  ext z
  by_cases hz : z.1.1 ∈ Ioc r (time r s δ)
  · have heq : e (⟨z.1,⟨hz,trivial⟩⟩,z.2) = z := by simp [e]
    rw [← heq,he.injective.extend_apply]
    simp [e,g,restoreV,hz]
  · have hnr : z ∉ Set.range e := by
      rintro ⟨y,rfl⟩
      exact hz y.1.property.1
    rw [Function.extend_apply' _ _ _ hnr]
    simp [restoreV,hz]

end Unified.BiasedShift
