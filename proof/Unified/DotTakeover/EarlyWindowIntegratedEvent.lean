import Unified.DotTakeover.EarlyWindowStoppedInput
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Identify the bracket with the integral of the actual indicator and verify
integrability. We use a single cadlag version to prove joint measurability
of the probabilities, and return to the original state at every point. -/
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
set_option maxHeartbeats 120000

/-- Both the centre and the state may vary. -/
theorem favorable_joint {u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    MeasurableSet {p : ℝ × FM | favorable u k H0 c0 C0 p.1 p.2} := by
  let κ : Kernel (ℝ × FM) ℝ := ⟨fun z => z.2.toMeasure,measurable_subtypeVal.comp measurable_snd⟩
  let B := {p : (ℝ × FM) × ℝ | dist p.2 p.1.1 < Real.sqrt u}
  have hB : MeasurableSet B :=
    measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_const
  have hb : Measurable (fun z : ℝ × FM => z.2.toMeasure (Metric.ball z.1 (Real.sqrt u))) :=
    Kernel.measurable_kernel_prodMk_left_of_finite (κ:=κ) hB
      (fun z => show IsFiniteMeasure z.2.toMeasure from inferInstance)
  have hm := (ClosedWindow.heat_joint (mul_pos (zero_lt_one.trans_le hH) hu)).measurable
  exact (measurableSet_le hm measurable_const).inter
    (measurableSet_le measurable_const hb.ennreal_toReal)

theorem joint_chance {Ω : Type*} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : (ℝ × ℝ) × Ω → FM} (hZ : Measurable Z)
    {u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    Measurable (fun p : ℝ × ℝ => Q.real
      {ω | favorable u k H0 c0 C0 p.2 (Z (p,ω))}) := by
  let g := fun z : (ℝ × ℝ) × Ω => (z.1.2, Z z)
  have hx : Measurable (fun z : (ℝ × ℝ) × Ω => z.1.2) := measurable_snd.comp measurable_fst
  have mg : Measurable g := hx.prodMk hZ
  have hA := mg (favorable_joint (k:=k) (c0:=c0) (C0:=C0) hu hH)
  exact (measurable_measure_prodMk_left (ν:=Q) hA).ennreal_toReal

theorem version_chance {Ω : Type*} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : (ℝ × ℝ) × Ω → FM} {Y : ℝ → Ω → FM} (hZ : Measurable Z)
    (heq : ∀ᵐ ω ∂Q, ∀ p : ℝ × ℝ, Y p.1 ω = Z (p,ω))
    {u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    Measurable (fun p : ℝ × ℝ => Q.real
      {ω | favorable u k H0 c0 C0 p.2 (Y p.1 ω)}) := by
  have eq (p : ℝ × ℝ) : Q.real {ω | favorable u k H0 c0 C0 p.2 (Y p.1 ω)} =
      Q.real {ω | favorable u k H0 c0 C0 p.2 (Z (p,ω))} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [heq] with ω hw
    simp only [hw p]
  simp_rw [eq]
  exact joint_chance hZ hu hH

theorem actual_probability_measurable {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Y : Paths.Process Ω} {w : Paths.Field Ω} {ν : FM} {α : ℝ}
    (dy : Paths.WeakData P F α ν Y w) (hqp : Q ≪ P)
    {h u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    Measurable (fun p : ℝ × ℝ => Q.real
      {ω | favorable u k H0 c0 C0 p.2 (Y (p.1-h+u).toNNReal ω)}) := by
  let T := fun z : (ℝ × ℝ) × Ω => (z.1.1-h+u).toNNReal
  have hT : Measurable T :=
    measurable_real_toNNReal.comp ((measurable_fst.fst.sub_const h).add_const u)
  let Z := fun z : (ℝ × ℝ) × Ω => (path ν Y z.2).val (T z)
  have hZ : Measurable Z := cad_eval_joint.comp (hT.prodMk ((path_meas dy).comp measurable_snd))
  have agree : ∀ᵐ ω ∂Q, ∀ p : ℝ × ℝ, Y (p.1-h+u).toNNReal ω = Z (p,ω) :=
    ((path_agrees dy).filter_mono hqp.ae_le).mono fun ω hw p => (hw _).symm
  exact version_chance (Y:=fun t => Y (t-h+u).toNNReal) hZ agree hu hH

/-- The actual indicator reading is integrable in space and time and its
iterated expectation equals the early bracket, with the original open ball. -/
theorem eventBracket_original {Ω : Type uΩ} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ d : ℝ} {L : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {X Y : Paths.Process Ω} {v w : Paths.Field Ω} {μ ν : FM}
    (hX : SchemePath L B.scheme γ μ X v) (hY : SchemePath L B.scheme γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {h u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    let Q := Bias.law P (ratio X Y d) 2
    let E := fun t x : ℝ => {ω |
      HeatStart.evolve (Y (t-h+u).toNNReal ω) (H0*u) x ≤ C0*u^k ∧
      c0*u^(k+1/2) ≤ (Y (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
    (∀ t x, MeasurableSet (E t x)) ∧
    Integrable (fun p : ℝ × ℝ => Q.real (E p.1 p.2))
      ((volume.restrict (Icc (5/4:ℝ) (3/2))).prod (volume.restrict (Icc (-2:ℝ) 2))) ∧
    eventBracket P X Y d h u k H0 c0 C0 =
      ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
        ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂Q := by
  intro Q E
  have pair : DotBias6.SameInput P F α γ μ ν X Y v w := by
    refine ⟨ho,?_⟩
    cases L with
    | white W => exact Or.inl ⟨rfl,W,B.scheme,hX,hY⟩
    | @marked δ D => exact Or.inr ⟨δ,rfl,D,B.ξ,B.pos,B.A,B.interval,B.bounded,B.full,hX,hY⟩
  obtain ⟨_,hm,hn,_,h0,_⟩ := DotBias6.sampling_law pair hd he 2
  let _ : IsProbabilityMeasure Q := Bias.probability hm hn h0 2
  have hqp : Q ≪ P := withDensity_absolutelyContinuous _ _
  have dy := (Strong.path_equation hY).2.1
  have hE (t x : ℝ) : MeasurableSet (E t x) :=
    (favorable_meas_state (x:=x) (k:=k) (c0:=c0) (C0:=C0) hu hH).preimage ((dy.adapted (t-h+u).toNNReal).mono (F.le _) le_rfl)
  refine ⟨hE,?_,?_⟩
  · have hprob : Measurable (fun p : ℝ × ℝ => Q.real (E p.1 p.2)) :=
      actual_probability_measurable (h:=h) (k:=k) (c0:=c0) (C0:=C0) dy hqp hu hH
    apply (integrable_const (1:ℝ)).mono' hprob.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  · unfold eventBracket
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    exact (integral_indicator_one (μ:=Q) (hE t x)).symm

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.eventBracket_original
