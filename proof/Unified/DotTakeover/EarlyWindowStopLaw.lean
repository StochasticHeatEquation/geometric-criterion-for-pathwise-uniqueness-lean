import Unified.DotTakeover.SampleUpperEntropy
import Unified.DotTakeover.EarlyWindowActualFinal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time H terminal)
open Unified.DotTakeover.SampleUpper (cad_eval_joint)
open Unified.DotTakeover.Occupation (FM)
open G23.JointLaw (path path_meas path_agrees)
open Unified.Local16.Bias
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1000000

/-- Optional sampling for the actual cadlag likelihood, including marked
jumps. Uses V20 rounded-stop L1 convergence, not continuity. -/
theorem stopped_cadlag_martingale {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X : ℝ≥0→Ω→ℝ} {τ : Ω→WithTop ℝ≥0}
    (hm : Martingale X F P) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hτ : IsStoppingTime F τ) : Martingale (stoppedProcess X τ) F P := by
  have hh := DotBias6.sample_limit hm hc hτ
  refine ⟨fun t => ((hh t).1 inferInstance).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hh t).2.1
    (fun _ _ _ => (hh s).2.1.integrableOn) ?_ ((hh s).1 inferInstance).aestronglyMeasurable).symm
  intro A hA _
  let B := A ∩ {ω | τ ω ≤ s}
  have hb : MeasurableSet[F s] B := hA.inter (hτ s)
  have hu : MeasurableSet[F s] (A \ B) := MeasurableSet.diff hA hb
  have hx : MeasurableSet[((isStoppingTime_const F t).min hτ).measurableSpace] (A \ B) := by
    refine ⟨le_iSup F s _ hu,fun u => ?_⟩
    rcases le_or_gt s u with h|h
    · exact (F.mono h _ hu).inter (((isStoppingTime_const F t).min hτ) u)
    · have he : (A \ B) ∩ {ω | min (t:WithTop ℝ≥0) (τ ω) ≤ u} = ∅ := by
        ext ω
        simp only [mem_inter_iff,Set.mem_sdiff,mem_ofPred_eq,B,mem_empty_iff_false,iff_false]
        rintro ⟨⟨ha,hn⟩,hle⟩
        exact (not_le.mpr (lt_min (WithTop.coe_lt_coe.mpr (h.trans_le hst))
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h)
            (le_of_not_gt fun e => hn ⟨ha,e.le⟩)))) hle
      rw [he]
      exact @MeasurableSet.empty Ω (F u)
  have he := (hh t).2.2 _ hx
  rw [← hm.setIntegral_eq hst hu] at he
  have hs : (∫ ω in A \ B, stoppedProcess X τ s ω ∂P) = ∫ ω in A \ B, X s ω ∂P := by
    apply setIntegral_congr_fun (F.le s _ hu)
    exact fun ω h => stoppedProcess_eq_of_le (le_of_not_gt fun e => h.2 ⟨h.1,e.le⟩)
  have he' := hs.trans he.symm
  have hB : (∫ ω in B, stoppedProcess X τ s ω ∂P) = ∫ ω in B, stoppedProcess X τ t ω ∂P := by
    apply setIntegral_congr_fun (F.le s _ hb)
    intro ω h
    rw [stoppedProcess_eq_of_ge h.2,stoppedProcess_eq_of_ge (h.2.trans (WithTop.coe_le_coe.mpr hst))]
  rw [setIntegral_sdiff (F.le s _ hb) (hh s).2.1.integrableOn inter_subset_left,
    setIntegral_sdiff (F.le s _ hb) (hh t).2.1.integrableOn inter_subset_left,hB] at he'
  exact sub_left_inj.mp he'

def actualStoppedSampleLaw {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E) : SampleLaw := by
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

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.stopped_cadlag_martingale
#print axioms Unified.DotTakeover.EarlyWindow.actualStoppedSampleLaw

