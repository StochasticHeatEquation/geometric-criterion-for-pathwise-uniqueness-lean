import Unified.DotTakeover.B31.HistoryDisplayDirect
import Unified.CoupleTrajectory
import Unified.Theory15.WeakRecord
import Mathlib.Probability.HasCondDistrib
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Joint measurable left-density event, formulated on the existing path and
density records with an arbitrary measurable noise coordinate. Only the
positive-time windows enter the matching condition. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.Decode
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace TopologicalSpace

abbrev JointTape (U : Type*) := (ℝ≥0 → FiniteMeasure ℝ) × Space × U

private def leftPick (k n : ℕ) (s : ℝ) :=
  denseSeq ℝ n ∈ Ioo (s - 1/((k:ℝ)+1)) s

private theorem leftPick_exists (k : ℕ) (s : ℝ) : ∃ n, leftPick k n s :=
  (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (sub_lt_self _ (by positivity)))

private def leftIndex (k : ℕ) (s : ℝ) : ℕ := by
  classical
  exact Nat.find (leftPick_exists k s)

private theorem leftIndex_mem (k : ℕ) (s : ℝ) :
    leftPick k (leftIndex k s) s := by
  classical
  exact Nat.find_spec (leftPick_exists k s)

/-- Each time evaluation is selected from a countable collection. -/
def leftRead (p : ℝ≥0 → FiniteMeasure ℝ) (s : ℝ) (j : Resolve.ProbeIndex) :=
  limsup (fun k => Gaussian.pair (p (denseSeq ℝ (leftIndex k s)).toNNReal)
    (Resolve.probe j)) atTop

private theorem probe_cont (j : Resolve.ProbeIndex) :
    Continuous (fun μ : FiniteMeasure ℝ => Gaussian.pair μ (Resolve.probe j)) :=
  FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id _

theorem meas_leftRead (j : Resolve.ProbeIndex) :
    Measurable (fun z : (ℝ≥0 → FiniteMeasure ℝ) × ℝ => leftRead z.1 z.2 j) := by
  classical
  letI : BorelSpace (FiniteMeasure ℝ) := Unified.Theory15.stateBorel
  apply Measurable.limsup
  intro k
  apply Measurable.find
    (f := fun n (z : (ℝ≥0 → FiniteMeasure ℝ) × ℝ) =>
      Gaussian.pair (z.1 (denseSeq ℝ n).toNNReal) (Resolve.probe j))
    (p := fun n z => leftPick k n z.2)
  · intro n
    exact (probe_cont j).measurable.comp ((measurable_pi_apply _).comp measurable_fst)
  · intro n
    exact (measurableSet_lt (measurable_snd.sub measurable_const) measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)

theorem leftRead_eq {p : ℝ≥0 → FiniteMeasure ℝ} (hp : IsCadlag p)
    {s : ℝ} (hs : 0 < s) (j : Resolve.ProbeIndex) :
    leftRead p s j = Gaussian.pair (p.leftLim s.toNNReal) (Resolve.probe j) := by
  let q := fun k => denseSeq ℝ (leftIndex k s)
  have hq (k : ℕ) : q k ∈ Ioo (s - 1/((k:ℝ)+1)) s := leftIndex_mem k s
  have ht : Tendsto q atTop (𝓝 s) := by
    have hl : Tendsto (fun k : ℕ => s - 1/((k:ℝ)+1)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun k => (hq k).1.le) (fun k => (hq k).2.le)
  have hn : Tendsto (fun k => (q k).toNNReal) atTop (𝓝[<] s.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto s).comp ht,
      .of_forall fun k => (Real.toNNReal_lt_toNNReal_iff hs).mpr (hq k).2⟩
  exact ((probe_cont j).tendsto _ |>.comp ((hp.tendsto_nhdsLT_leftLim _).comp hn)).limsup_eq

/-- A jointly measurable representative of the actual Space record. -/
def densityRead (e : Space) (s y : ℝ) : ℝ≥0 :=
  display (id : Space → Space) s.toNNReal e y

theorem meas_densityRead :
    Measurable (fun p : (Space × ℝ) × ℝ => densityRead p.1.1 p.1.2 p.2) :=
  display_meas_direct

def densityMass (e : Space) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (densityRead e s y : ℝ≥0∞)

def densityTest (e : Space) (s : ℝ) (j : Resolve.ProbeIndex) : ℝ :=
  ∫ y, (densityRead e s y : ℝ) * Resolve.probe j y

theorem meas_densityMass : Measurable (fun z : Space × ℝ => densityMass z.1 z.2) :=
  meas_densityRead.coe_nnreal_ennreal.lintegral_prod_right'

theorem meas_densityTest (j : Resolve.ProbeIndex) :
    Measurable (fun z : Space × ℝ => densityTest z.1 z.2 j) :=
  (meas_densityRead.coe_nnreal_real.mul ((Resolve.probe j).continuous.measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

variable {U : Type*} [MeasurableSpace U]

def leftMatches (z : JointTape U) (s : ℝ) : Prop :=
  densityMass z.2.1 s ≠ ∞ ∧
  ∀ j, leftRead z.1 s j = densityTest z.2.1 s j

private theorem meas_left_coord {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    Measurable (fun p : (A × B × C) × D => (p.1.1,p.2)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

private theorem meas_density_coord {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    Measurable (fun p : (A × B × C) × D => (p.1.2.1,p.2)) :=
  (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd

private theorem measurable_pair_match {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {J : Type*} [Countable J]
    (m : B × ℝ → ℝ≥0∞) (l : J → A × ℝ → ℝ) (r : J → B × ℝ → ℝ)
    (hm : Measurable m) (hl : ∀ j, Measurable (l j)) (hr : ∀ j, Measurable (r j)) :
    MeasurableSet {p : (A × B × C) × ℝ | m (p.1.2.1,p.2) ≠ ∞ ∧
      ∀ j, l j (p.1.1,p.2) = r j (p.1.2.1,p.2)} := by
  have hD := meas_density_coord (A := A) (B := B) (C := C) (D := ℝ)
  have hL := meas_left_coord (A := A) (B := B) (C := C) (D := ℝ)
  have hS := (measurableSet_eq_fun (hm.comp hD) (measurable_const (a := (∞ : ℝ≥0∞)))).compl.inter
    (MeasurableSet.iInter fun j : J => measurableSet_eq_fun ((hl j).comp hL) ((hr j).comp hD))
  convert hS using 1
  ext p
  simp [Function.comp_def, hD, hL]

set_option maxHeartbeats 6000000 in
theorem measurable_leftMatches :
    MeasurableSet {p : JointTape U × ℝ | leftMatches p.1 p.2} :=
  measurable_pair_match (C := U) (J := Resolve.ProbeIndex)
    (fun z => densityMass z.1 z.2) (fun j z => leftRead z.1 z.2 j)
    (fun j z => densityTest z.1 z.2 j) meas_densityMass meas_leftRead meas_densityTest

def mismatch : JointTape U × ℝ → ℝ≥0∞ := by
  classical
  exact {p : JointTape U × ℝ | leftMatches p.1 p.2}.piecewise (fun _ => 0) (fun _ => 1)

theorem meas_mismatch : Measurable (mismatch (U:=U)) := by
  classical
  unfold mismatch
  exact Measurable.piecewise measurable_leftMatches measurable_const measurable_const

def jointLeftDensityEvent (U : Type*) [MeasurableSpace U] : Set (JointTape U) :=
  {z | ∀ n : ℕ, (∫⁻ s in Ioc (0:ℝ) (n:ℝ), mismatch (z,s)) = 0}

theorem jointLeftDensityEvent_meas : MeasurableSet (jointLeftDensityEvent U) := by
  have he : jointLeftDensityEvent U =
    ⋂ n : ℕ, {z | (∫⁻ s in Ioc (0:ℝ) (n:ℝ), mismatch (z,s)) = 0} := by
    ext z; simp [jointLeftDensityEvent]
  rw [he]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun
    (Measurable.lintegral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) (n:ℝ))) meas_mismatch)
    measurable_const

end SHEUnified.Group11.Fibre.Decode

#print axioms SHEUnified.Group11.Fibre.Decode.jointLeftDensityEvent_meas
#print axioms SHEUnified.Group11.Fibre.Decode.leftRead_eq
