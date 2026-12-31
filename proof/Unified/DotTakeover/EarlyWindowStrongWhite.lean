import Unified.DotTakeover.EarlyWindowConditionalReader
import Unified.Local16.StrongSharedKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open Strong
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw cell path path_meas)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

theorem represented_noise_eq {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {sol : Family E} {ρ : Measure E} {K : Laws E} {f : Reader E}
    (hf : RepresentsFamily sol ρ K f) {μ : FM} {J : Measure (E × Cad)}
    (h : Swapped sol μ J) : J.fst = ρ := by
  have he := (hf.unique _ _ h).trans (hf.unique _ _ (hf.law μ)).symm
  have mfun : Measurable (fun a : E => (a,f (μ,a))) := measurable_id.prodMk
    (hf.measurable.comp measurable_prodMk_left)
  rw [he,Measure.fst,Measure.map_map measurable_fst mfun]
  simp [Function.comp_def]

theorem represented_average {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {sol : Family E} {ρ : Measure E} {K : Laws E} {f : Reader E}
    (hf : RepresentsFamily sol ρ K f) {Q : FM → ProbabilityMeasure (Joint E)}
    (huQ : ∀ μ R, sol μ R → R = Q μ) {s : ℝ} (hs : 0 < s) (k c C : ℝ) (v : ℝ≥0) (μ : FM) :
    (∫ a, barPsi s k c C ((f (μ,a)).val v) ∂ρ) =
      ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q μ)) := by
  obtain ⟨Q',hQ',he⟩ := hf.law μ
  rw [huQ μ Q' hQ'] at he
  let g := fun z : E × Cad => barPsi s k c C (z.2.val v)
  have mg : Measurable g := (barPsi_meas hs k c C).comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_snd))
  have mfun : Measurable (fun a : E => (a,f (μ,a))) := measurable_id.prodMk
    (hf.measurable.comp measurable_prodMk_left)
  calc
    _ = ∫ z, g z ∂ρ.map (fun a => (a,f (μ,a))) :=
      (integral_map mfun.aemeasurable mg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂(Q μ : Measure (Joint E)).map Prod.swap := by rw [he]
    _ = ∫ z : Joint E, barPsi s k c C (z.1.val v) ∂(Q μ : Measure (Joint E)) :=
      integral_map measurable_swap.aemeasurable mg.aestronglyMeasurable
    _ = _ := by
      rw [← barPsi_integral hs k c C,ClosedWindow.terminal,ProbabilityMeasure.toMeasure_map]
      have mv : Measurable (fun z : Joint E => z.1.val v) :=
        (measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_fst)
      exact (integral_map mv.aemeasurable (barPsi_meas hs k c C).aestronglyMeasurable).symm
theorem white_conditional_ordinary_window {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed 2) (ha : RootAux.Admissible 2 γ)
    {W : WhiteNoise P F} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : WhitePath W b.scheme γ μ X u)
    (Q : FM → ProbabilityMeasure (Joint WhiteData))
    (huQ : ∀ ν R, WhiteLaw.{0} b.regular γ ν R → R = Q ν)
    {s : ℝ} (hs : 0 < s) (k c C : ℝ) (r v : ℝ≥0) :
    (fun w => ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q (X r w)))) =ᵐ[P]
      P[(fun w => barPsi s k c C (X (r+v) w)) | F r] := by
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := white_measurable_family b ha
  letI := hρ
  letI := hK
  have hWeak := white_weak_after (b:=b) sol hf r
  have hMarg := white_cut_marginals (b:=b) sol r
  let J := cutLaw P (path μ X) (futureWhite W r) r
  haveI : IsProbabilityMeasure J := ⟨by dsimp [J,cutLaw]; rw [Measure.map_apply
    (cut_meas (path_meas sol.data) (white_future W r).1 r) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change ∀ᵐ ν ∂J.fst, Swapped (WhiteLaw.{0} b.regular γ) ν (J.condKernel ν) at hWeak
  change ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = P.map (futureWhite W r) ∧ _ at hMarg
  obtain ⟨ν,hW,hN,_⟩ := (hWeak.and hMarg).exists
  have hNoise : P.map (futureWhite W r) = ρ := hN.symm.trans (represented_noise_eq hf hW)
  let A (i : Sheet .all) := (cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
  have hA (i) (p) (hp : p ∈ (A i).carrier) : (r:ℝ) < p.1 :=
    lt_of_le_of_lt (NNReal.coe_le_coe.mpr (show r ≤ r + startQ i.val from le_self_add)) hp.1.1
  have hi (i : Sheet .all) : Measurable[futureNoise W.value r] (W.value (A i)) :=
    Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (r:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,hA i⟩)
  have hm : Measurable[futureNoise W.value r] (futureWhite W r) := by
    let := futureNoise W.value r
    exact measurable_pi_iff.mpr fun i => (hi i).const_mul (Real.sqrt 2)
  have hind := indep_of_indep_of_le_right (W.future r) hm.comap_le
  let g := fun z : FM × WhiteData => barPsi s k c C ((f z).val v)
  have mg : Measurable g := (barPsi_meas hs k c C).comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp hf.measurable))
  have hce := conditional_reader (F.le r) (sol.data.adapted r) (white_future W r).1 hind g mg
    (fun z => ⟨barPsi_nonneg _ _ _ _ _,barPsi_le_one _ _ _ _ _⟩)
  have hr' (ν : FM) : (∫ a, g (ν,a) ∂P.map (futureWhite W r)) =
      ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q ν)) := by
    rw [hNoise]
    exact represented_average hf huQ hs k c C v ν
  simp_rw [hr'] at hce
  have hre := white_restart_all (b:=b) sol hf r
  have hh : (fun w => g (X r w,futureWhite W r w)) =ᵐ[P] (fun w => barPsi s k c C (X (r+v) w)) :=
    hre.mono fun w hw => congrArg (barPsi s k c C) (hw v).symm
  exact hce.trans (condExp_congr_ae hh)

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.represented_noise_eq
#print axioms Unified.DotTakeover.EarlyWindow.represented_average
#print axioms Unified.DotTakeover.EarlyWindow.white_conditional_ordinary_window
