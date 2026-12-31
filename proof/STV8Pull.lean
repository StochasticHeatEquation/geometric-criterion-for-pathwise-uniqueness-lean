import STV8Both

/-! Produce the negative killed mass from the positive one by the
prescribed inverse edit. This pathwise construction commutes with the
same evaluation from both starts and the untouched future input. -/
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

open SHEUnified.Group19.Killed (Right FixedPull)
variable {B : Set Ω} {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

def pullMass (B : Set Ω) (η : Ω → Ω) (V : ℝ≥0 → Ω → ℝ) :=
  fun s => B.indicator (fun w => V s (η w))

omit [IsProbabilityMeasure P] [MeasurableSpace E] in
theorem pulled_fixed (e : Swap P F t N A B θ η) (maps : MapsTo θ A B) (T : ℝ≥0)
    (V : ℝ≥0 → Ω → ℝ) : FixedPull P A θ t T (pullMass B η V) V := by
  intro s _
  filter_upwards [e.left,ae_restrict_mem (F.le t _ e.forward.cut)] with w he ha
  rw [pullMass,indicator_of_mem (maps ha),he]

theorem pulled_right (e : Swap P F t N A B θ η) (hr : Right P t T V) :
    Right P t T (pullMass B η V) := by
  filter_upwards [(ae_restrict_iff' (F.le _ _ e.image)).mp (e.backward.move.pull
    (p:=fun w => IsRightContinuousOn (fun s => V s w) (Icc t T)) hr)] with w hw
  by_cases hb : w ∈ B
  · simp only [pullMass,indicator_of_mem hb]
    exact hw hb
  · simp only [pullMass,indicator_of_notMem hb]
    exact fun _ _ => continuousWithinAt_const

/-- Any fixed rule on the centered cut states and the common ordinary
input, in particular the evaluation of a shared killed construction. -/
def byStarts (R : State → State → E → ℝ≥0 → ℝ) (x : ℝ) (X : Paths.Process Ω)
    (t : ℝ≥0) (N : Ω → E) (A : Set Ω) (θ η : Ω → Ω) :=
  fun s => A.indicator (fun w => R (centerState x (X t (θ w)))
    (centerState x (X t (η w))) (N w) s)

theorem pulled_starts (e : Swap P F t N A B θ η) (x : ℝ) (X : Paths.Process Ω)
    (R : State → State → E → ℝ≥0 → ℝ) :
    ∀ᵐ w ∂P, ∀ s, pullMass B η (byStarts R x X t N A θ id) s w =
      byStarts R x X t N B id η s w := by
  have back : ∀ᵐ w ∂P.restrict B, η w ∈ A :=
    e.pull (p := fun w => w ∈ A) (ae_restrict_mem (F.le _ _ e.forward.cut))
  have mb := F.le _ _ e.image
  filter_upwards [(ae_restrict_iff' mb).mp e.backward.future,
    (ae_restrict_iff' mb).mp e.right,(ae_restrict_iff' mb).mp back] with w hw hi ha s
  by_cases hb : w ∈ B
  · simp only [pullMass,byStarts,indicator_of_mem hb,indicator_of_mem (ha hb),id_eq,
      hw hb,hi hb]
  · simp only [pullMass,byStarts,indicator_of_notMem hb]

variable {h : ℝ} {r n : Trial P F q H a K C h}
    {fut : ℝ≥0 → Ω → E}

theorem pulled_gap (e : Swap P F r.t (fut r.t) r.cut n.cut θ η)
    (exit : ExitData r X θ id δ c) (time : n.t = r.t) :
    ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
      pullMass n.cut η r.M (v+n.t) w = gapAt n.cut X n.t id η v w := by
  have back : ∀ᵐ w ∂P.restrict n.cut, η w ∈ r.cut :=
    e.pull (p := fun w => w ∈ r.cut) (ae_restrict_mem (F.le _ _ r.mc))
  have mb := F.le _ _ e.image
  have hm := e.backward.move.pull
    (p:=fun w => ∀ v : ℝ≥0, v ≤ 2-r.t → r.M (v+r.t) w = gapAt r.cut X r.t θ id v w)
    exit.matching
  filter_upwards [(ae_restrict_iff' mb).mp hm,(ae_restrict_iff' mb).mp e.right,
    (ae_restrict_iff' mb).mp back] with w hw hi ha v hv
  rw [time] at hv ⊢
  by_cases hb : w ∈ n.cut
  · rw [pullMass,indicator_of_mem hb,hw hb v hv]
    simp only [gapAt,afterCut,indicator_of_mem hb,indicator_of_mem (ha hb),id_eq,hi hb]
  · simp [pullMass,gapAt,afterCut,hb]


/-- These two canonical masses are used only up to physical time two.
Neither sign needs a version outside the observed cut interval. -/
theorem transported_edits (e : Swap P F r.t (fut r.t) r.cut n.cut θ η)
    (maps : MapsTo θ r.cut n.cut) (exit : ExitData r X θ id δ c)
    (time : n.t = r.t) (hr : Right P r.t 2 r.mass)
    (neg : ∀ᵐ w ∂P, ∀ s ∈ Icc r.t 2, n.M s w = pullMass n.cut η r.M s w)
    (small : ∀ᵐ w ∂P, ∀ s ∈ Icc r.t 2, n.mass s w = pullMass n.cut η r.mass s w) :
    EditsAt r n X fut θ η δ c := by
  refine ⟨e,maps,exit,?_,hr,?_,?_⟩
  · filter_upwards [neg,pulled_gap e exit time] with w hw hm v hv
    have hs : v+n.t ∈ Icc r.t 2 := by
      rw [time] at hv ⊢
      exact in_cut r hv
    exact (hw _ hs).trans (hm v hv)
  · filter_upwards [small,pulled_right e hr] with w hw hm s hs
    exact (hm s hs).congr (fun u hu => hw u hu.1) (hw s hs)
  · intro s hs
    have hx := e.forward.move.pull
      (p := fun w => ∀ t ∈ Icc r.t 2, n.mass t w = pullMass n.cut η r.mass t w) small
    filter_upwards [hx,pulled_fixed e maps 2 r.mass s hs] with w hw hm
    exact (hw s hs).trans hm

/-- In the shared-input realization, evaluation of the same rule at the
two signed restarts implies the negative killed mass formula. -/
theorem read_killed_neg (e : Swap P F r.t (fut r.t) r.cut n.cut θ η)
    (R : State → State → E → ℝ≥0 → ℝ)
    (pos : ∀ᵐ w ∂P, ∀ s ∈ Icc r.t 2, r.mass s w =
      byStarts R r.x X r.t (fut r.t) r.cut θ id s w)
    (neg : ∀ᵐ w ∂P, ∀ s ∈ Icc r.t 2, n.mass s w =
      byStarts R r.x X r.t (fut r.t) n.cut id η s w) :
    ∀ᵐ w ∂P, ∀ s ∈ Icc r.t 2, n.mass s w = pullMass n.cut η r.mass s w := by
  have he := e.backward.move.pull (p := fun w => ∀ s ∈ Icc r.t 2, r.mass s w =
    byStarts R r.x X r.t (fut r.t) r.cut θ id s w) pos
  filter_upwards [neg,pulled_starts e r.x X R,(ae_restrict_iff' (F.le _ _ e.image)).mp he]
    with w hn hs hp s h
  rw [hn s h,← hs s]
  by_cases hb : w ∈ n.cut
  · simp only [pullMass,indicator_of_mem hb,hp hb s h]
  · simp only [pullMass,indicator_of_notMem hb]

end DS5.Success.V8
#print axioms DS5.Success.V8.pulled_starts
#print axioms DS5.Success.V8.transported_edits
#print axioms DS5.Success.V8.read_killed_neg
