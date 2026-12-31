import Unified.DotTakeover.EarlyWindowStrongMarked
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16 Unified.Stable
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open Strong
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw cell path path_meas)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

theorem represented_observable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {sol : Family E} {ρ : Measure E} {K : Laws E} {f : Reader E}
    (hf : RepresentsFamily sol ρ K f) {Q : FM → ProbabilityMeasure (Joint E)}
    (huQ : ∀ μ R, sol μ R → R = Q μ) (ψ : FM → ℝ) (mψ : Measurable ψ) (v : ℝ≥0) (μ : FM) :
    (∫ a, ψ ((f (μ,a)).val v) ∂ρ) =
      (∫ ν, ψ ν ∂(ClosedWindow.terminal v (Q μ) : Measure FM)) := by
  obtain ⟨Q',hQ',he⟩ := hf.law μ
  rw [huQ μ Q' hQ'] at he
  let g := fun z : E × Cad => ψ (z.2.val v)
  have mg : Measurable g := mψ.comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_snd))
  have mfun : Measurable (fun a : E => (a,f (μ,a))) := measurable_id.prodMk
    (hf.measurable.comp measurable_prodMk_left)
  calc
    _ = ∫ z, g z ∂ρ.map (fun a => (a,f (μ,a))) :=
      (integral_map mfun.aemeasurable mg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂(Q μ : Measure (Joint E)).map Prod.swap := by rw [he]
    _ = ∫ z : Joint E, ψ (z.1.val v) ∂(Q μ : Measure (Joint E)) :=
      integral_map measurable_swap.aemeasurable mg.aestronglyMeasurable
    _ = _ := by
      rw [ClosedWindow.terminal,ProbabilityMeasure.toMeasure_map]
      have mv : Measurable (fun z : Joint E => z.1.val v) :=
        (measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_fst)
      exact (integral_map mv.aemeasurable mψ.aestronglyMeasurable).symm
theorem white_conditional_terminal {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed 2) (ha : RootAux.Admissible 2 γ)
    {W : WhiteNoise P F} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : WhitePath W b.scheme γ μ X u)
    (Q : FM → ProbabilityMeasure (Joint WhiteData))
    (huQ : ∀ ν R, WhiteLaw.{0} b.regular γ ν R → R = Q ν)
    (ψ : FM → ℝ) (mψ : Measurable ψ) (hψ : ∀ ν, 0 ≤ ψ ν ∧ ψ ν ≤ 1) (r v : ℝ≥0) :
    (fun w => (∫ z, ψ z ∂(ClosedWindow.terminal v (Q (X r w)) : Measure FM))) =ᵐ[P]
      P[(fun w => ψ (X (r+v) w)) | F r] := by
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
  let g := fun z : FM × WhiteData => ψ ((f z).val v)
  have mg : Measurable g := mψ.comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp hf.measurable))
  have hce := conditional_reader (F.le r) (sol.data.adapted r) (white_future W r).1 hind g mg
    (fun z => hψ ((f z).val v))
  have hr' (ν : FM) : (∫ a, g (ν,a) ∂P.map (futureWhite W r)) =
      (∫ z, ψ z ∂(ClosedWindow.terminal v (Q ν) : Measure FM)) := by
    rw [hNoise]
    exact represented_observable hf huQ ψ mψ v ν
  simp_rw [hr'] at hce
  have hre := white_restart_all (b:=b) sol hf r
  have hh : (fun w => g (X r w,futureWhite W r w)) =ᵐ[P] (fun w => ψ (X (r+v) w)) :=
    hre.mono fun w hw => congrArg ψ (hw v).symm
  exact hce.trans (condExp_congr_ae hh)

theorem marked_conditional_terminal (δ : Stable.Index) {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed δ.val) (ha : RootAux.Admissible δ.val γ)
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : MarkedPath D b.scheme γ μ X u)
    (Q : FM → ProbabilityMeasure (Joint MarkedData))
    (huQ : ∀ ν R, MarkedLaw.{0} (α:=δ) b.regular γ ν R → R = Q ν)
    (ψ : FM → ℝ) (mψ : Measurable ψ) (hψ : ∀ ν, 0 ≤ ψ ν ∧ ψ ν ≤ 1) (r v : ℝ≥0) :
    (fun w => (∫ z, ψ z ∂(ClosedWindow.terminal v (Q (X r w)) : Measure FM))) =ᵐ[P]
      P[(fun w => ψ (X (r+v) w)) | F r] := by
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := marked_measurable_family δ b ha
  letI := hρ
  letI := hK
  have hWeak := marked_weak_after (b:=b) sol hf r
  have hMarg := marked_cut_marginals (b:=b) sol r
  let J := cutLaw P (path μ X) (futureArray D r) r
  haveI : IsProbabilityMeasure J := ⟨by dsimp [J,cutLaw]; rw [Measure.map_apply
    (cut_meas (path_meas sol.data) (futureArray_meas_filtered D r) r) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change ∀ᵐ ν ∂J.fst, Swapped (MarkedLaw.{0} (α:=δ) b.regular γ) ν (J.condKernel ν) at hWeak
  change ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = P.map (futureArray D r) ∧ _ at hMarg
  obtain ⟨ν,hW,hN,_⟩ := (hWeak.and hMarg).exists
  have hNoise : P.map (futureArray D r) = ρ := hN.symm.trans (represented_noise_eq hf hW)
  have hind := future_array_indep_real D r
  let g := fun z : FM × MarkedData => ψ ((f z).val v)
  have mg : Measurable g := mψ.comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp hf.measurable))
  have hce := conditional_reader (F.le r) (sol.data.adapted r) (futureArray_meas_filtered D r) hind g mg
    (fun z => hψ ((f z).val v))
  have hr' (ν : FM) : (∫ a, g (ν,a) ∂P.map (futureArray D r)) =
      (∫ z, ψ z ∂(ClosedWindow.terminal v (Q ν) : Measure FM)) := by
    rw [hNoise]
    exact represented_observable hf huQ ψ mψ v ν
  simp_rw [hr'] at hce
  have hre := marked_restart_all (b:=b) sol hf r
  have hh : (fun w => g (X r w,futureArray D r w)) =ᵐ[P] (fun w => ψ (X (r+v) w)) :=
    hre.mono fun w hw => congrArg ψ (hw v).symm
  exact hce.trans (condExp_congr_ae hh)

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.represented_observable
#print axioms Unified.DotTakeover.EarlyWindow.white_conditional_terminal
#print axioms Unified.DotTakeover.EarlyWindow.marked_conditional_terminal

