import Unified.DotTakeover.EarlyWindowStopLaw
import Unified.DotTakeover.EarlyWindowPolyActual
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindowPoly
open Unified.DotTakeover.EarlyWindow
universe u
open SHEUnified.G20Exact.Entropy (Time H terminal)
open Unified.DotTakeover.SampleUpper (cad_eval_joint)
open G23.JointLaw (path path_meas path_agrees)
open Unified.Local16.Bias
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1000000

def actualStoppedSampleLaw {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E) : SampleLaw.{u} := by
  let Ds := stoppedProcess Z θ
  let D := fun t : Time => Ds t.val.toNNReal
  let Y' := fun t : Time => fun w => (path ν Y w).val t.val.toNNReal
  have hmart := stopped_cadlag_martingale hm hc hs
  have hmD : Martingale D (restrictFiltration F) P := by
    refine ⟨fun t => hmart.1 t.val.toNNReal,?_⟩
    intro s t hst
    exact hmart.2 (Real.toNNReal_mono hst)
  have hnn : ∀ t : Time, 0≤ᵐ[P] D t := by
    intro t
    filter_upwards [hn] with w hw
    exact hw _
  have hz : ∀ᵐ w ∂P, Ds 0 w=1 := by
    filter_upwards [h0] with w hw; change stoppedProcess Z θ 0 w = 1; rw [stoppedProcess_eq_of_le (by exact bot_le : ((0:ℝ≥0):WithTop ℝ≥0)≤θ w),hw]
  have hmean : ∀ t : Time, (∫ w, D t w ∂P)=1 := by
    intro t
    have h := hmart.setIntegral_eq (show (0:ℝ≥0)≤t.val.toNNReal from bot_le) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at h
    change (∫ w, Ds t.val.toNNReal w ∂P)=1
    rw [← h,integral_congr_ae hz]
    simp
  have hterm : terminal.val.toNNReal = (2:ℝ≥0) := by norm_num [terminal]
  have hLaw : DotBias6.stopLaw P Z θ = P.withDensity (fun w => ENNReal.ofReal (D terminal w)) := by
    unfold DotBias6.stopLaw D Ds
    rw [hterm]
    congr 1
    funext w
    have ht' : θ w ≤ ((2:ℝ≥0):WithTop ℝ≥0) := by exact_mod_cast ht w
    exact congrArg ENNReal.ofReal (stoppedProcess_eq_of_ge (u:=Z) ht').symm
  have hcurv := DotBias6.entropy_curve hm hn hc h0 hs ht hEnt
  have hHE (t : Time) : H P (D t)=DotBias6.H (Bias.law P Z 2) Z θ t.val.toNNReal := (hcurv.2 _).2.2.2.symm
  have hYae : ∀ᵐ w ∂P, ∀ t : Time, Y' t w=Y t.val.toNNReal w :=
    (path_agrees dy).mono fun w hw t => hw t.val.toNNReal
  have hAd : Adapted (restrictFiltration F) Y' := by
    intro t A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (dy.adapted t.val.toNNReal hA)
    filter_upwards [hYae] with w hw
    exact show Y' t w∈A ↔ Y t.val.toNNReal w∈A from by rw [hw t]
  have htMeas : Measurable (fun p : Time×Ω => p.1.val.toNNReal) :=
    measurable_real_toNNReal.comp (measurable_subtype_coe.comp measurable_fst)
  have hjoint : Measurable (Function.uncurry Y') :=
    cad_eval_joint.comp (htMeas.prodMk ((path_meas dy).comp measurable_snd))
  letI : IsProbabilityMeasure (Bias.law P Z 2) := Bias.probability hm hn h0 2
  exact
    { Ω := Ω
      P := P
      Q := Bias.law P Z 2
      Qs := DotBias6.stopLaw P Z θ
      F := restrictFiltration F
      D := D
      Y := Y'
      mart := hmD
      nn := hnn
      mean := hmean
      law := hLaw
      entropy := fun t => (hcurv.2 t.val.toNNReal).2.2.1
      entropy_mono := fun s t hst => by change H P (D s) ≤ H P (D t); rw [hHE,hHE]; exact hcurv.1 (Real.toNNReal_mono hst)
      entropy_nonneg := fun t => by rw [hHE]; exact (hcurv.2 _).1
      ad := hAd
      joint := hjoint }

end Unified.DotTakeover.EarlyWindowPoly
#print axioms Unified.DotTakeover.EarlyWindowPoly.actualStoppedSampleLaw
