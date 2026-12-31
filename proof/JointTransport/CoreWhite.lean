import JointTransport.CoreBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Couple Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe v u
variable {Ω : Type u} {B : Type v} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c} {p : Ω → B}
    {α γ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u₀ : Paths.Field Ω}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

def imageWhiteAE (W : WhiteNoise P F) (hp : MeasurePreserving p P R)
    (hpast : ∀ t, @Measurable Ω B (F t) (H t) p)
    (Z : B → WhiteSignal) (hm : Measurable Z) (he : ∀ A, (fun w => Z (p w) A) =ᵐ[P] W.value A)
    (ha : ∀ (t : ℝ≥0) (A : NoiseSet), (∀ u ∈ A.carrier, u.1 ≤ (t:ℝ)) → Measurable[H t] (fun z => Z z A)) :
    WhiteNoise R H where
  value A z := Z z A
  measurable A := (measurable_pi_apply A).comp hm
  gaussian n A b := by
    obtain ⟨v,hv,hl⟩ := W.gaussian n A b
    refine ⟨v,hv,?_⟩
    have hj : Measurable (fun z => ∑ i, b i * Z z (A i)) :=
      Finset.measurable_fun_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply _).comp hm)
    rw [← hp.map_eq, Measure.map_map hj hp.measurable]
    rw [← hl]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun i => he (A i))] with w hw
    simp only [Function.comp_def,hw]
  past := ha
  future t := by
    refine indep_image hp (H.le t) ?_ ?_
    · unfold futureNoise
      exact iSup_le fun A => ((measurable_pi_apply A.val).comp hm).comap_le
    refine indep_of_indep_of_le_left ?_ (hpast t).comap_le
    unfold futureNoise
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact indep_versions (fun i => he i.val) (W.future t)

theorem white_decoder (W : WhiteNoise P F) :
    ∃ f : (WhiteIndex → ℝ) → WhiteSignal, Measurable f ∧
      ∀ A, (fun w => f (whiteCode W w) A) =ᵐ[P] W.value A := by
  have ex (A : NoiseSet) : ∃ f : (WhiteIndex → ℝ) → ℝ, Measurable f ∧
      (fun w => f (whiteCode W w)) =ᵐ[P] W.value A := by
    have hm := whiteCode_value W A
    obtain ⟨g,hg,he⟩ := hm.stronglyMeasurable_mk.measurable.exists_eq_measurable_comp
    refine ⟨g,hg,?_⟩
    change (g ∘ whiteCode W) =ᵐ[P] W.value A
    rw [← he]
    exact hm.ae_eq_mk.symm
  choose f hf he using ex
  exact ⟨fun z A => f A z,measurable_pi_iff.mpr hf,he⟩

variable [F.IsComplete P] [F.IsRightContinuous]

theorem core_white_driver (W : WhiteNoise P F) (hd : Paths.WeakData P F α μ X u₀) :
    ∃ (B : Type v) (_ : MeasurableSpace B) (R : Measure B) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace B)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (p : Ω → B) (x : B → Cad) (V : WhiteNoise R H),
      Core R ∧ MeasurePreserving p P R ∧ (∀ t, @Measurable Ω B (F t) (H t) p) ∧
      Measurable x ∧ Adapted H (track x) ∧ x ∘ p =ᵐ[P] path μ X ∧
      ∀ A, (fun w => V.value A (p w)) =ᵐ[P] W.value A := by
  obtain ⟨B,c,R,hR,H,hc,hr,p,x,Z,hco,hp,hp',hx,had,he,hZ,hU,hpast⟩ :=
    canonical_core.{v} hd (measurable_whiteCode W)
  obtain ⟨f,hf,eg⟩ := white_decoder W
  let S := f ∘ Z
  have hS : Measurable S := hf.comp hZ
  have hs (A : NoiseSet) : (fun w => S (p w) A) =ᵐ[P] W.value A := by
    simp only [S,Function.comp_def,hU]
    exact eg A
  let V := imageWhiteAE W hp hp' S hS hs (fun t A ht => hpast _ t
    ((measurable_pi_apply A).comp hS) (past_version (W.past t A ht) (hs A)))
  refine ⟨B,c,R,hR,H,hc,hr,p,x,V,hco,hp,hp',hx,had,?_,hs⟩
  filter_upwards [he,path_agrees hd] with w hw hw'
  exact Subtype.ext (funext fun t => (hw t).trans (hw' t).symm)

end Unified.JointTransport

#check @Unified.JointTransport.imageWhiteAE
#print axioms Unified.JointTransport.imageWhiteAE
#check @Unified.JointTransport.white_decoder
#print axioms Unified.JointTransport.white_decoder
#check @Unified.JointTransport.core_white_driver
#print axioms Unified.JointTransport.core_white_driver
