import DS5PhysicalGrowth
import Unified.Local17.ZoomJumpEquation
import Unified.Local17.ZoomWalsh

/-! Unit time change, spatial translation only. Keep the clipped
    coefficient, the actual predictable left density, and every mark. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong SheTheorem
open Unified.Theory07.Killing
open DS5.Success
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.PairFive.Restart (Seed CenterRoom)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Ordered
set_option maxHeartbeats 1600000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u v
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
  {x y : State} {E : Type} [MeasurableSpace E] {f : Reader E} {N : Ω → E}
  {ρ : Measure E} {L : Laws E} [IsMarkovKernel L]
  {α γ k c C H R m ξ₀ r₀ : ℝ} {J : ℕ} {j : Stable.Index}

open Unified.Local17 Unified.Local17.Zoom
open Unified.Local17.Physical (focus focus_meas)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {μ : State} {X Y : Paths.Process Ω} {u : Paths.Field Ω}


def move (b : Fixed α) (a : ℝ) : Fixed α where
  ξ := b.ξ
  pos := b.pos
  A := (fun z => a+z) ⁻¹' b.A
  interval := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    exact b.interval.out hx hy (show a+z ∈ Icc (a+x) (a+y) from
      ⟨add_le_add_right hz.1 _,add_le_add_right hz.2 _⟩)
  bounded := by
    intro h
    obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp (b.bounded h)
    exact Metric.isBounded_iff.mpr ⟨C,fun x hx y hy => by
      simpa only [dist_add_left] using hC (show a+x ∈ b.A from hx) (show a+y ∈ b.A from hy)⟩
  full := by intro e; rw [b.full e,preimage_univ]

theorem amp_one (b : Fixed α) (a : ℝ) (γ : ℝ) (u : Paths.Field Ω) :
    amplitude (move b a).scheme γ (field 1 0 a u) =
      field 1 0 a (amplitude b.scheme γ u) := by
  classical
  funext t w y
  simp [SHEClosed.Actual.amplitude,Fixed.scheme,move,field]

theorem recenter (a : ℝ) (h : Paths.WeakData P F α μ X u) :
    Paths.WeakData P (changed F (show (0:ℝ≥0) < 1 from one_pos)) α
      (focus 1 0 a μ) (Zoom.process 1 0 a X) (field 1 0 a u) := by
  have ht : (0:ℝ≥0) < 1 := one_pos
  refine ⟨fun t => (focus_meas _ _ _).comp (h.adapted (1*t)),?_,
    h.cadlag.mono fun w hw => Jump.cadlag ht 0 a (X:=X) (w:=w) hw,
    fun e => (h.gaussian e).mono fun w hw => transformed_continuous 1 0 a hw,
    field_predictable ht 0 a h.predictable,?_⟩
  · filter_upwards [h.initial] with w hw
    simp [Zoom.process,hw]
  · filter_upwards [h.leftDensity,Measure.quasiMeasurePreserving_fst.ae h.cadlag,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
      with p hp hc ht'
    rw [Jump.left ht 0 a (X:=X) (w:=p.1) hc (Real.toNNReal_pos.mpr ht')]
    apply focus_density ht 0 a
    · exact (SHEClosed.Joint.predictable_measurable F h.predictable).comp
        (show Measurable (fun y : ℝ => ((1*p.2.toNNReal,p.1),y)) by fun_prop)
    · rw [one_mul]; exact hp

theorem as_measure (a : ℝ) (x : State) :
    (focus 1 0 a x).toMeasure = SHEUnified.PairFive.Restart.centered a x.toMeasure := by
  change ENNReal.ofReal (((1:ℝ≥0):ℝ)^(-(0:ℝ)-1/2)) •
    x.toMeasure.map (fun y => (y-a)/Real.sqrt ((1:ℝ≥0):ℝ)) = _
  simp [SHEUnified.PairFive.Restart.centered]

theorem same_total (a : ℝ) (x : State) :
    (focus 1 0 a x).mass = x.mass := by
  apply NNReal.eq
  rw [DS5.Cut.total_mass,DS5.Cut.total_mass]
  unfold SHEUnified.PairFive.Restart.total
  rw [as_measure,SHEUnified.PairFive.Restart.centered,Measure.real,Measure.real,Measure.map_apply
    (show Measurable (fun y : ℝ => y-a) by fun_prop) MeasurableSet.univ,preimage_univ]

theorem same_order (a : ℝ) (ord : Ordered P X Y) :
    Ordered P (Zoom.process 1 0 a X) (Zoom.process 1 0 a Y) := by
  filter_upwards [ord] with w hw t
  simp only [Zoom.process,NNReal.coe_one,one_mul,as_measure,SHEUnified.PairFive.Restart.centered]
  exact Measure.map_mono (hw t) (show Measurable (fun y : ℝ => y-a) by fun_prop)

theorem same_tube (a : ℝ) : PhysicalTube P (Zoom.process 1 0 a X)
    (Zoom.process 1 0 a Y) m J H R ↔ PhysicalTube P X Y m J H R := by
  simp only [PhysicalTube,gapMass,Zoom.process,NNReal.coe_one,one_mul,same_total]

#print axioms amp_one
#print axioms recenter
#print axioms as_measure
#print axioms same_total
#print axioms same_order
#print axioms same_tube
end DS5.Ordered
