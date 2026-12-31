import Unified.CoupleProductBase

/-! Push forward arbitrary almost-sure properties. Conditional witnesses
on the standard core avoid any measurability assumption on the property
or the image of a full set. Only a measurable diagonal is needed in the
target space. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Unified.Couple

variable {Ω E β : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableEq E]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E} {G : Ω → Prop} {H : E → Prop}

omit [IsProbabilityMeasure P] in
private lemma push_null_event {f : Ω → β} (hf : Measurable f) {S : Set β}
    (hs : NullMeasurableSet S (P.map f)) (ha : ∀ᵐ ω ∂P, f ω ∈ S) :
    ∀ᵐ b ∂P.map f, b ∈ S := by
  obtain ⟨U,hu,he⟩ := hs
  have ha' : ∀ᵐ b ∂P.map f, b ∈ U := by
    apply (ae_map_iff hf.aemeasurable hu).mpr
    filter_upwards [ha,ae_of_ae_map hf.aemeasurable he] with ω hw hew
    exact hew.mp hw
  filter_upwards [ha',he] with b hb heb
  exact heb.mpr hb

private lemma witness_core [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} {g : β → Ω}
    (hy : Measurable Y) (hg : NullMeasurable g (P.map Y)) (hi : Function.LeftInverse g Y)
    (hz : Measurable Z) (ha : ∀ᵐ ω ∂P, G ω) :
    ∀ᵐ e ∂P.map Z, ∃ ω, Z ω = e ∧ G ω := by
  obtain ⟨U,hsub,hu,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let J := fun ω => (Z ω,Y ω)
  have hj : Measurable J := hz.prodMk hy
  let R := P.map J
  have hsnd : R.map Prod.snd = P.map Y := by
    rw [show R = P.map J from rfl,Measure.map_map measurable_snd hj]
    rfl
  have h2 : NullMeasurable (fun p : E × β => g p.2) R := by
    intro S hS
    obtain ⟨T,hT,ht⟩ := hg hS
    rw [← hsnd] at ht
    exact ⟨Prod.snd ⁻¹' T, measurable_snd hT, ae_of_ae_map measurable_snd.aemeasurable ht⟩
  have h1 : NullMeasurable (Prod.fst : E × β → E) R := measurable_fst.nullMeasurable
  let S : Set (E × β) := {p | Z (g p.2) = p.1 ∧ g p.2 ∉ U}
  have hs : NullMeasurableSet S R :=
    (measurableSet_eq_fun (hz.comp h2.measurable') h1.measurable').inter
      (h2.measurable' hu.compl)
  have he : ∀ᵐ p ∂(P.map Z) ⊗ₘ condDistrib Y Z P, p ∈ S := by
    rw [compProd_map_condDistrib hz.aemeasurable hy.aemeasurable]
    apply push_null_event hj hs
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with ω hw
    change Z (g (Y ω)) = Z ω ∧ g (Y ω) ∉ U
    rw [hi ω]
    exact ⟨rfl,hw⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd he] with e he'
  obtain ⟨b,hb⟩ := he'.exists
  exact ⟨g b,hb.1,by_contra fun h => hb.2 (hsub h)⟩

theorem Core.witness (hc : Core P) (hz : Measurable Z) (ha : ∀ᵐ ω ∂P, G ω) :
    ∀ᵐ e ∂P.map Z, ∃ ω, Z ω = e ∧ G ω := by
  obtain ⟨m₀,hle,hs,hnull⟩ := hc
  have hg : @NullMeasurable Ω Ω m₀ m id (P.trim hle) := fun S hS => hnull S hS
  rw [trim_eq_map hle] at hg
  exact @witness_core Ω E Ω m _ _ m₀ P _ Z G hs (nonempty_of_isProbabilityMeasure (m0:=m) P)
    id id (measurable_id'' hle) hg (fun _ => rfl) hz ha

theorem Core.support (hc : Core P) (hz : Measurable Z) (ha : ∀ᵐ ω ∂P, H (Z ω)) :
    ∀ᵐ e ∂P.map Z, H e := by
  filter_upwards [hc.witness hz ha] with e he
  obtain ⟨ω,rfl,hw⟩ := he
  exact hw

/-- Transfer to any realization of the same law. -/
theorem Core.transfer (hc : Core P) (hz : Measurable Z) {Δ : Type*} [MeasurableSpace Δ]
    {Q : Measure Δ} {W : Δ → E} (hw : Measurable W) (hl : P.map Z = Q.map W)
    (ha : ∀ᵐ ω ∂P, H (Z ω)) : ∀ᵐ z ∂Q, H (W z) := by
  have ht := hc.support hz ha
  rw [hl] at ht
  exact ae_of_ae_map hw.aemeasurable ht

end Unified.Couple
#print axioms Unified.Couple.Core.transfer
#print axioms Unified.Couple.Core.witness
#print axioms Unified.Couple.Core.support
