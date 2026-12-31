import Unified.DotTakeover.Zoom.Return
import Mathlib.Probability.Independence.Basic

/- Conditional estimates on an arbitrary ambient space by testing every
   past event A.  Independence is required of the whole sigma field. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
namespace Unified.DotTakeover.Zoom

variable {Ω E H : Type*} {S : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} {N : Ω → E} {B : Set H} {D : Set (H × E)} {c : ℝ}

theorem record_set (hs : S ≤ m) (hx : Measurable[S] X) (hn : Measurable N)
    (ind : Indep S (MeasurableSpace.comap N inferInstance) P)
    (mb : MeasurableSet B) (md : MeasurableSet D) (hc : 0 ≤ c)
    (row : ∀ x ∈ B, c ≤ P.real {w | (x,N w) ∈ D}) {A : Set Ω} (ma : MeasurableSet[S] A) :
    P.real (A ∩ X ⁻¹' B) * c ≤ P.real (A ∩ {w | (X w,N w) ∈ D}) := by
  let Y := fun w => (X w,flag A w)
  let U : Set (H × ℝ) := {p | p.1 ∈ B ∧ p.2 = 1}
  let V : Set ((H × ℝ) × E) := {p | p.1 ∈ U ∧ (p.1.1,p.2) ∈ D}
  have my : Measurable[S] Y := hx.prodMk (measurable_const.indicator ma)
  have my' := my.mono hs le_rfl
  have sep : IndepFun Y N P := indep_of_indep_of_le_left ind my.comap_le
  have mu : MeasurableSet U := (measurable_fst mb).inter
    (measurableSet_eq_fun measurable_snd measurable_const)
  have mv : MeasurableSet V := (measurable_fst mu).inter
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) md)
  have eu : Y ⁻¹' U = A ∩ X ⁻¹' B := by
    ext w
    by_cases a : w ∈ A <;> simp [Y,U,flag,a]
  have ev : (fun w => (Y w,N w)) ⁻¹' V ⊆ A ∩ {w | (X w,N w) ∈ D} := by
    intro w hw
    have h : w ∈ Y ⁻¹' U := hw.1
    rw [eu] at h
    exact ⟨h.1,hw.2⟩
  have lb : ENNReal.ofReal c * P (A ∩ X ⁻¹' B) ≤ P (A ∩ {w | (X w,N w) ∈ D}) := by
    refine le_trans ?_ (measure_mono ev)
    rw [← Measure.map_apply (my'.prodMk hn) mv,
      sep.map_prod_eq_prod_map_map my'.aemeasurable hn.aemeasurable,Measure.prod_apply mv]
    have e : ENNReal.ofReal c * P (A ∩ X ⁻¹' B) =
        ∫⁻ p, U.indicator (fun _ => ENNReal.ofReal c) p ∂P.map Y := by
      rw [lintegral_indicator mu,lintegral_const,Measure.restrict_apply_univ,
        Measure.map_apply my' mu,eu]
    rw [e]
    refine lintegral_mono fun p => ?_
    by_cases h : p ∈ U
    · rw [indicator_of_mem h,Measure.map_apply hn (measurable_prodMk_left mv)]
      have e : N ⁻¹' (Prod.mk p ⁻¹' V) = {w | (p.1,N w) ∈ D} := by
        ext w
        simp only [mem_preimage,V,mem_ofPred_eq,h,true_and]
      rw [e]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr (row _ h.1)
    rw [indicator_of_notMem h]
    exact bot_le
  have l := ENNReal.toReal_mono (measure_ne_top _ _) lb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,mul_comm,← measureReal_def,
    ← measureReal_def] at l

theorem record_ce (hs : S ≤ m) (hx : Measurable[S] X) (hn : Measurable N)
    (ind : Indep S (MeasurableSpace.comap N inferInstance) P)
    (mb : MeasurableSet B) (md : MeasurableSet D) (hc : 0 ≤ c)
    (row : ∀ x ∈ B, c ≤ P.real {w | (x,N w) ∈ D})
    {G : Set Ω} (mg : MeasurableSet G) (agree : ∀ᵐ w ∂P, w ∈ G ↔ (X w,N w) ∈ D) :
    ∀ᵐ w ∂P.restrict (X ⁻¹' B), c ≤ (P[flag G | S]) w := by
  let f := (X ⁻¹' B).indicator (fun _ => c)
  have hm : StronglyMeasurable[S] f := stronglyMeasurable_const.indicator (hx mb)
  have hi : Integrable f P := (integrable_const _).indicator (hs _ (hx mb))
  have hg : Integrable (flag G) P := (integrable_const _).indicator mg
  have low : f ≤ᵐ[P] P[flag G | S] := by
    apply ae_le_of_ae_le_trim (hm:=hs)
    refine ae_le_of_forall_setIntegral_le (hi.trim hs hm)
      (Integrable.trim hs integrable_condExp stronglyMeasurable_condExp) ?_
    intro A ma _
    have eq : G =ᵐ[P] {w | (X w,N w) ∈ D} := eventuallyEqSet_iff.2 agree
    have e := measure_congr (ae_eq_set_inter (show A =ᵐ[P] A from .refl _ _) eq)
    rw [← setIntegral_trim hs hm ma,← setIntegral_trim hs stronglyMeasurable_condExp ma,
      setIntegral_condExp hs hg ma]
    unfold f flag
    rw [setIntegral_indicator (hs _ (hx mb)),setIntegral_indicator mg,setIntegral_const,
      setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,measureReal_def,measureReal_def,e]
    exact record_set hs hx hn ind mb md hc row ma
  filter_upwards [ae_restrict_of_ae low,ae_restrict_mem (hs _ (hx mb))] with w l a
  rwa [show f w = c from indicator_of_mem a _] at l

end Unified.DotTakeover.Zoom
