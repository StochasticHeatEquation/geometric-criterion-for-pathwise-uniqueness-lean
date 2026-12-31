import Unified.DotTakeover.EarlyWindowStrongWhite
import Unified.DotTakeover.EarlyWindowStableFuture

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16 Unified.Stable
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

theorem marked_conditional_ordinary_window (δ : Stable.Index) {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed δ.val) (ha : RootAux.Admissible δ.val γ)
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : MarkedPath D b.scheme γ μ X u)
    (Q : FM → ProbabilityMeasure (Joint MarkedData))
    (huQ : ∀ ν R, MarkedLaw.{0} (α:=δ) b.regular γ ν R → R = Q ν)
    {s : ℝ} (hs : 0 < s) (k c C : ℝ) (r v : ℝ≥0) :
    (fun w => ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q (X r w)))) =ᵐ[P]
      P[(fun w => barPsi s k c C (X (r+v) w)) | F r] := by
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
  let g := fun z : FM × MarkedData => barPsi s k c C ((f z).val v)
  have mg : Measurable g := (barPsi_meas hs k c C).comp
    ((measurable_pi_apply v).comp (measurable_subtypeVal.comp hf.measurable))
  have hce := conditional_reader (F.le r) (sol.data.adapted r) (futureArray_meas_filtered D r) hind g mg
    (fun z => ⟨barPsi_nonneg _ _ _ _ _,barPsi_le_one _ _ _ _ _⟩)
  have hr' (ν : FM) : (∫ a, g (ν,a) ∂P.map (futureArray D r)) =
      ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q ν)) := by
    rw [hNoise]
    exact represented_average hf huQ hs k c C v ν
  simp_rw [hr'] at hce
  have hre := marked_restart_all (b:=b) sol hf r
  have hh : (fun w => g (X r w,futureArray D r w)) =ᵐ[P] (fun w => barPsi s k c C (X (r+v) w)) :=
    hre.mono fun w hw => congrArg (barPsi s k c C) (hw v).symm
  exact hce.trans (condExp_congr_ae hh)

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.marked_conditional_ordinary_window
