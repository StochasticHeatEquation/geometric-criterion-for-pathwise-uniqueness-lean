import Unified.DotTakeover.EarlyWindowStopLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time H terminal)
open Unified.DotTakeover.SampleUpper (bracket paperReadEarly readEarly earlySet s1)
open Unified.DotTakeover.Occupation (FM)
open G23.JointLaw (path path_meas path_agrees)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit_pos)
open Unified.Local16.Bias
attribute [local instance] SampleLaw.m SampleLaw.pProb SampleLaw.qProb SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1000000

theorem actual_stopped_sample_bound {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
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

theorem actual_stopped_sample_tv {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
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

theorem actual_stopped_bracket_eq {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Z : ℝ≥0→Ω→ℝ} {Y : Paths.Process Ω} {uy : Paths.Field Ω} {ν : FM} {α γ : ℝ}
    (dy : Paths.WeakData P F α ν Y uy)
    (hm : Martingale Z F P) (hn : ∀ᵐ w ∂P, ∀ t, 0≤Z t w)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Z t w)) (h0 : ∀ᵐ w ∂P, Z 0 w=1)
    {θ : Ω→WithTop ℝ≥0} (hs : IsStoppingTime F θ) (ht : ∀ w, θ w≤(2:WithTop ℝ≥0))
    {E : ℝ} (hEnt : DotBias6.EntropyThrough (Bias.law P Z 2) F Z θ E)
    (g : PaperGrid) (hi : 2≤g.i) (hD0 : 4≤g.D0) (H0 c0 C0 : ℝ) :
    let S := actualStoppedSampleLaw dy hm hn hc h0 hs ht hEnt
    sampledBracket S (meshSize g.i) g.q (Unified.Local16.Window05.k α γ) H0 c0 C0 =
      bracket (paperReadEarly (Bias.law P Z 2) Y g α γ H0 c0 C0) := by
  intro S
  unfold sampledBracket bracket paperReadEarly readEarly earlySet
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht'
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hh := Unified.DotTakeover.SampleUpper.paper_mesh_small g hi
  have h4 := Unified.DotTakeover.SampleUpper.paper_four_q g hD0
  have hu : 0<(g.q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos g.i hD0)
  have hc' : t-(meshSize g.i:ℝ)+(g.q:ℝ)∈Icc (0:ℝ) 2 := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hClamp := clamp_val hc'
  have hqp : Bias.law P Z 2 ≪ P := withDensity_absolutelyContinuous _ _
  change (Bias.law P Z 2).real {w | favorable (g.q:ℝ) (Unified.Local16.Window05.k α γ) H0 c0 C0 x
      ((path ν Y w).val (clampTime (t-(meshSize g.i:ℝ)+(g.q:ℝ))).val.toNNReal)} =
    (Bias.law P Z 2).real {w | favorable (g.q:ℝ) (Unified.Local16.Window05.k α γ) H0 c0 C0 x (Y (s1 (meshSize g.i) g.q t) w)}
  unfold s1
  rw [hClamp]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [(path_agrees dy).filter_mono hqp.ae_le] with w hw
  simp only [mem_setOf_eq,hw]

/-- The actual terminal probability measure of the realized ordinary
regularized law, rather than a new transition kernel. -/
def actualTerminalProb {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {L : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : Unified.Hit27.Realized L B γ K)
    (v : ℝ≥0) (μ : FM) : ProbabilityMeasure FM := by
  refine ⟨K v μ,?_⟩
  obtain ⟨X,z,hs,hm⟩ := hK μ
  rw [← hm v]
  have hmeas : Measurable (X v) :=
    ((Unified.Local16.Window05.original_inputs hs).2.2.adapted v).mono (F.le _) le_rfl
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ,preimage_univ,measure_univ]⟩

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.actual_stopped_sample_bound
#print axioms Unified.DotTakeover.EarlyWindow.actual_stopped_sample_tv
#print axioms Unified.DotTakeover.EarlyWindow.actual_stopped_bracket_eq
#print axioms Unified.DotTakeover.EarlyWindow.actualTerminalProb

