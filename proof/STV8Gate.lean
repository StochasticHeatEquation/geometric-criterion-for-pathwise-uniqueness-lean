import STV8KilledEdits
import DS5ReadRows
import DS5GateBefore09

/-! L17 StartReading from the physical initial restriction and the
backward test at the cut. Its budget is supplied by the actual driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}
    {δ : Ω → State} {ζ : ℝ≥0 → Ω → State}

omit [IsProbabilityMeasure Q] in
theorem start_reading (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') (sched : FarPair.Schedule Ξ Q W p'.t p'.x p'.J)
    (init : ∀ᵐ w ∂P.restrict p'.cut,
      (ζ p'.t w).toMeasure = (δ w).toMeasure.restrict (p'.J p'.t))
    (read : ∀ᵐ w ∂P, p'.X 2 p'.t w =
      ∫ y, FarPair.survival Q W p'.J p'.t 2 y ∂(ζ p'.t w).toMeasure) :
    DS5.Cut.StartReading p' δ W Q J := by
  filter_upwards [ae_restrict_of_ae read,init] with w h₁ h₂
  rw [h₁,h₂]
  exact survival_restricted hJ hj h sched _

open DS5.Gate09 DS5.Grid Unified.Couple Unified.Stable Unified.DotTakeover.Zoom
variable {n base : Trial P F q H a K C (s J)} {b p₀ d₀ B : ℝ}
    {D : ClockRoot.Driver P F α}

theorem gate_profile {S : Set Ω} (ms : MeasurableSet[F base.t] S)
    (sel : ∀ᵐ z ∂P, z ∈ S → z ∈ selected base X θ δ D k d₀ B ∧ θ z ≠ z)
    (gate : ∀ᵐ z ∂P, 0 < base.w z → p₀ ≤ P[flag S | F (base.t-(s J).toNNReal)] z)
    (time : p'.t = base.t) (pos : p'.x = base.x) (weight : p'.w =ᵐ[P] base.w)
    (cut : ∀ᵐ z ∂P, z ∈ p'.cut ↔ z ∈ S) :
    (∀ᵐ w ∂P.restrict p'.cut, Profile p'.x k C (s J) (δ w) (X p'.t w)) ∧
    (∀ᵐ w ∂P, 0 < p'.w w → p₀ ≤ P[p'.gate | F (p'.t-(s J).toNNReal)] w) := by
  refine ⟨?_,gate_trim (p:=base) ms gate p' time
    (weight.mono fun _ hw hw₀ => hw ▸ hw₀) (cut.mono fun _ he => he.mpr)⟩
  filter_upwards [ae_restrict_mem (F.le p'.t _ p'.mc),ae_restrict_of_ae cut,
    ae_restrict_of_ae sel] with z hz hc hs
  rw [time,pos]
  exact (hs (hc.mp hz)).1.2.2.2.2.1
variable {D₀ : ℝ} {hq : 2 < q} {hk : 0 < K} {S : Set Ω}


theorem before_white_from_killed [F.IsComplete P] [F.IsRightContinuous]
    {V : WhiteNoise P F} {reg : Fixed 2} (ad : RootAux.Admissible 2 γ)
    (orig : WhitePath V reg.scheme γ μ X p)
    (ms : MeasurableSet[F base.t] S)
    (sel : ∀ᵐ z ∂P, z ∈ S → z ∈ selected base X θ δ D k d₀ B ∧ θ z ≠ z)
    (gate : ∀ᵐ z ∂P, 0 < base.w z → p₀ ≤ P[flag S | F (base.t-(s J).toNNReal)] z)
    (time : p'.t = base.t) (pos : p'.x = base.x) (weight : p'.w =ᵐ[P] base.w)
    (cut : ∀ᵐ z ∂P, z ∈ p'.cut ↔ z ∈ S)
    (edit : EditsAt p' n X (futureWhite V) θ η δ b)
    (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') (sched : FarPair.Schedule Ξ Q W p'.t p'.x p'.J)
    (init : ∀ᵐ w ∂P.restrict p'.cut,
      (ζ p'.t w).toMeasure = (δ w).toMeasure.restrict (p'.J p'.t))
    (read : ∀ᵐ w ∂P, p'.X 2 p'.t w =
      ∫ y, FarPair.survival Q W p'.J p'.t 2 y ∂(ζ p'.t w).toMeasure)
    (drive : ∀ me : MeasurableSet (p'.success (R⁻¹/2) R),
      FarPair.OnWalsh (p'.label D₀ hq hk (s_pos J) me) V) :
    Before.{v,w} p' n X θ (futureWhite V) k b p₀ J := by
  obtain ⟨prof,start⟩ := gate_profile ms sel gate time pos weight cut
  exact before_white_of_read ad orig rfl edit prof sched.brownian
    (start_reading hJ hj h sched init read) start drive

theorem before_marked_from_killed [F.IsComplete P] [F.IsRightContinuous]
    {j : Stable.Index} {V : MarkedPRM j P F} {reg : Fixed j.val} (ad : RootAux.Admissible j.val γ)
    (orig : MarkedPath V reg.scheme γ μ X p)
    (ms : MeasurableSet[F base.t] S)
    (sel : ∀ᵐ z ∂P, z ∈ S → z ∈ selected base X θ δ D k d₀ B ∧ θ z ≠ z)
    (gate : ∀ᵐ z ∂P, 0 < base.w z → p₀ ≤ P[flag S | F (base.t-(s J).toNNReal)] z)
    (time : p'.t = base.t) (pos : p'.x = base.x) (weight : p'.w =ᵐ[P] base.w)
    (cut : ∀ᵐ z ∂P, z ∈ p'.cut ↔ z ∈ S)
    (edit : EditsAt p' n X (futureArray V) θ η δ b)
    (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') (sched : FarPair.Schedule Ξ Q W p'.t p'.x p'.J)
    (init : ∀ᵐ w ∂P.restrict p'.cut,
      (ζ p'.t w).toMeasure = (δ w).toMeasure.restrict (p'.J p'.t))
    (read : ∀ᵐ w ∂P, p'.X 2 p'.t w =
      ∫ y, FarPair.survival Q W p'.J p'.t 2 y ∂(ζ p'.t w).toMeasure)
    (drive : ∀ me : MeasurableSet (p'.success (R⁻¹/2) R),
      FarPair.OnStable (p'.label D₀ hq hk (s_pos J) me) V) :
    Before.{v,w} p' n X θ (futureArray V) k b p₀ J := by
  obtain ⟨prof,start⟩ := gate_profile ms sel gate time pos weight cut
  exact before_marked_of_read ad orig rfl edit prof sched.brownian
    (start_reading hJ hj h sched init read) start drive

end DS5.Success.V8
#print axioms DS5.Success.V8.start_reading
#print axioms DS5.Success.V8.before_white_from_killed
#print axioms DS5.Success.V8.before_marked_from_killed
