import Unified.DotTakeover.EarlyWindowPolyActual
import DotBias6.SampleActual
import CellKernel20
import Mathlib.MeasureTheory.Function.Floor

/-! A direct connection to the original tilted pair. The joint evaluation and
stopping arguments here are extracted from SampleUpperJoint and
EarlyWindowStopLaw/StopGlue in occupation-sample-shared-coexist-migration-r1.
They precede the occupation and short-Laplace arguments logically. Keep this
module independent of those arguments. -/
noncomputable section
universe uΩ
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open SHEUnified.G20Exact.Entropy (Time H terminal)
open G23.JointLaw (path path_meas path_agrees Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
open Unified.Local16.Bias
attribute [local instance] EarlyWindowPoly.SampleLaw.m EarlyWindowPoly.SampleLaw.pProb EarlyWindowPoly.SampleLaw.qProb SHEUnified.R2B.weak_borel
  SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1400000

open Strong (Cad)
open SHEUnified.G20Cells (cutApprox cutApprox_tendsto)
section JointEvaluation
local instance : TopologicalSpace.PseudoMetrizableSpace FM := SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

theorem cad_eval_joint : Measurable (fun z : ℝ≥0×Cad => z.2.val z.1) := by
  let τ : ℝ≥0×Cad → WithTop ℝ≥0 := fun z => z.1
  let f : ℝ≥0 → (ℝ≥0×Cad) → FM := fun t z => z.2.val t
  let F : ℝ≥0 → MeasurableSpace (ℝ≥0×Cad) := fun _ => inferInstance
  have hF : Monotone F := fun _ _ _ => le_rfl
  have hle : ∀ t, F t ≤ (inferInstance : MeasurableSpace (ℝ≥0×Cad)) := fun _ => le_rfl
  have ht (t : ℝ≥0) : MeasurableSet[F t] {z | τ z ≤ ↑t} := by
    change MeasurableSet {z : ℝ≥0×Cad | (z.1:WithTop ℝ≥0) ≤ ↑t}
    simp only [WithTop.coe_le_coe]
    exact measurableSet_le measurable_fst measurable_const
  have hf (t : ℝ≥0) : Measurable (f t) :=
    (measurable_pi_apply t).comp (measurable_subtypeVal.comp measurable_snd)
  have hstep (n : ℕ) : Measurable (fun z => f (cutApprox τ n z) z) :=
    SHEUnified.G20Cells.grid_meas hF hle ht hf n
  apply measurable_of_tendsto_metrizable' atTop hstep
  apply tendsto_pi_nhds.mpr
  intro z
  have ht' := cutApprox_tendsto τ z
  have hc := (isRightContinuous_iff_continuousWithinAt_Ici.mp z.2.property.isRightContinuous) z.1
  change Tendsto (fun n => cutApprox τ n z) atTop (𝓝[≥] z.1) at ht'
  exact hc.tendsto.comp ht'

end JointEvaluation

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

def actualStoppedSampleLaw {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E) : EarlyWindowPoly.SampleLaw.{uΩ} := by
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
    measurable_real_toNNReal.comp (measurable_subtypeVal.comp measurable_fst)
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

theorem actual_stopped_sample_bound {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E) :
    let S := actualStoppedSampleLaw dy hm hn hc h0 hs ht hEnt
    H S.P (S.D terminal)≤E := by
  intro S
  change (∫ w, stoppedProcess Z θ terminal.val.toNNReal w *
    Real.log (stoppedProcess Z θ terminal.val.toNNReal w) ∂P)≤E
  have h := (DotBias6.entropy_curve hm hn hc h0 hs ht hEnt).2 terminal.val.toNNReal
  rw [← h.2.2.2]
  exact h.2.1

theorem actual_stopped_sample_tv {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E e : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E)
    (hr : (Bias.law P Z 2).real (DotBias6.early θ 2)≤e) :
    let S := actualStoppedSampleLaw dy hm hn hc h0 hs ht hEnt
    ∀ A, MeasurableSet A → S.Q.real A ≤ S.Qs.real A+e := by
  intro S A hA
  change (Bias.law P Z 2).real A ≤ (DotBias6.stopLaw P Z θ).real A+e
  have h := (DotBias6.stop_tv hm hn hc h0 hs ht hA).trans hr
  have h' : |(DotBias6.stopLaw P Z θ).real A-(Bias.law P Z 2).real A|≤e := h
  linarith only [(abs_le.mp h').1]

/-- The two-dimensional bracket under the original, unstopped terminal tilt.
The state here is the given process itself at t - h + u. -/
def eventBracket {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Paths.Process Ω)
    (d h u k H0 c0 C0 : ℝ) : ℝ :=
  ∫ t in Icc (5/4 : ℝ) (3/2), ∫ x in Icc (-2 : ℝ) 2,
    (Bias.law P (ratio X Y d) 2).real
      {ω | favorable u k H0 c0 C0 x (Y (t-h+u).toNNReal ω)}

/-- A witness on the same noise branch as the pair. -/
def onDriver {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : ℝ} (S : EarlyWindowPoly.SampleLaw.{uΩ}) (γ : ℝ) (L : ClockRoot.Driver P F α) : Strong.Fixed α → Prop :=
  match L with
  | .white _ => fun B => EarlyWindowPoly.WhiteSampleActual S B γ
  | @ClockRoot.Driver.marked _ _ _ _ _ δ _ => fun B => EarlyWindowPoly.MarkedSampleActual δ S B γ

/-- Construct the stopped data directly from a pair of regularized solutions.
In particular the error depends only on the truncated gain parameters.
No estimate about the early event occurs in the construction. -/
theorem stopped_pair {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ d K G : ℝ} {L : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {X Y : Paths.Process Ω} {v w : Paths.Field Ω} {μ ν : FM}
    (hX : SchemePath L B.scheme γ μ X v) (hY : SchemePath L B.scheme γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hg : 0 < G)
    (hG : (∫ ω, min K (Real.log (ratio X Y d 2 ω)) ∂Bias.law P (ratio X Y d) 2) < G) :
    ∃ S : EarlyWindowPoly.SampleLaw.{uΩ},
      H S.P (S.D terminal) ≤ DotBias6.lowConstant α * (1+G) ∧
      (∀ A, MeasurableSet A → S.Q.real A ≤ S.Qs.real A + DotBias6.remainder G K) ∧
      onDriver S γ L B ∧
      ∀ h u k H0 c0 C0 : ℝ, 0 < u → u ≤ h → h ≤ 1/4 →
        EarlyWindowPoly.sampledBracket S h u k H0 c0 C0 = eventBracket P X Y d h u k H0 c0 C0 := by
  have pair : DotBias6.SameInput P F α γ μ ν X Y v w := by
    refine ⟨ho,?_⟩
    cases L with
    | white W => exact Or.inl ⟨rfl,W,B.scheme,hX,hY⟩
    | @marked δ D => exact Or.inr ⟨δ,rfl,D,B.ξ,B.pos,B.A,B.interval,B.bounded,B.full,hX,hY⟩
  obtain ⟨ha,hm,hn,hc,h0,hel⟩ := DotBias6.sampling_law pair hd he 2
  obtain ⟨θ,hs,ht,hEnt,hrisk⟩ := DotBias6.choose_stop hm hn hc h0 ha hg hG hel
  have dy := (Strong.path_equation hY).2.1
  let S := actualStoppedSampleLaw dy hm hn hc h0 hs ht hEnt
  refine ⟨S, (actual_stopped_sample_bound dy hm hn hc h0 hs ht hEnt).trans
    (DotBias6.low_constants ha hg).1,
    actual_stopped_sample_tv dy hm hn hc h0 hs ht hEnt hrisk, ?_, ?_⟩
  · have hag : ∀ᵐ ω ∂P, ∀ t : Time,
        (path ν Y ω).val t.val.toNNReal = Y t.val.toNNReal ω :=
      (path_agrees dy).mono fun ω hw t => hw t.val.toNNReal
    cases L with
    | white W =>
      exact ⟨F, (show F.IsComplete P from inferInstance), (show F.IsRightContinuous from inferInstance),
        W, Y, w, ν, hY, rfl, hag⟩
    | @marked δ D =>
      exact ⟨F, (show F.IsComplete P from inferInstance), (show F.IsRightContinuous from inferInstance),
        D, Y, w, ν, hY, rfl, hag⟩
  · intro h u k H0 c0 C0 hu huh hh
    unfold EarlyWindowPoly.sampledBracket eventBracket
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht'
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    have hcl := clamp_val (show t-h+u ∈ Icc (0:ℝ) 2 from
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    let Q := Bias.law P (ratio X Y d) 2
    have hqp : Q ≪ P := withDensity_absolutelyContinuous _ _
    change Q.real {ω | favorable u k H0 c0 C0 x
        ((path ν Y ω).val (clampTime (t-h+u)).val.toNNReal)} =
      Q.real {ω | favorable u k H0 c0 C0 x (Y (t-h+u).toNNReal ω)}
    rw [hcl]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [(path_agrees dy).filter_mono hqp.ae_le] with ω hw
    simp only [hw]

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.stopped_pair
