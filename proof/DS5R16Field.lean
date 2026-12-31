import DS5R16Threshold
import DS5R16Restricted

/-! Actual calendar pairings suffice for every tested label. The exit law
    used for the edit is restricted to the initial ball for the killed process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open Unified.Theory07.Killing (coord Wiener Wiener_brownian PathR)
open DS5.Cut (StartReading)
open DS5.Ordered
open Group17.StableArray (futureArray)

structure FieldRows (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (q H a K A h : ℝ) (v₀ : Label h → Ω → ℝ) (hh : 0 < h) (J : ℕ)
    (T : labels h → Ω → Ω) (L₀ : ℝ≥0) where
  d : Bool → labels h → Trial P F q H a K A h
  time : ∀ s i, ((d s i).t : ℝ) = i.val.1
  centre : ∀ s i, (d s i).x = i.val.2
  weights : ∀ s i, (d s i).w =ᵐ[P] byLabel hh v₀ i
  ν : Bool → labels h → ℝ≥0 → Ω → State
  δ : labels h → Ω → State
  entry : ∀ i, let p := d true i
    ∀ᵐ z ∂P.restrict p.cut, (ν true i p.t z).toMeasure =
      (δ i z).toMeasure.restrict (p.J p.t)
  ball : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, p.J r = window p.t p.x K q J r
  sup : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, (ν s i r z : Measure ℝ) (p.J r)ᶜ = 0
  mass : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, p.mass r z = (ν s i r z : Measure ℝ).real univ
  pair : ∀ s i, let p := d s i
    ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ z ∂P, p.X v r z =
      ∫ y, FarPair.survival Wiener coord p.J r v y ∂(ν s i r z : Measure ℝ)
  density : ∀ i, TestDensity P (d true i).cut (T i) L₀ ∧
    (∀ᵐ z ∂P.restrict (d true i).cut, (d true i).w (T i z) = (d true i).w z)

variable {hh : 0 < h} {T : labels h → Ω → Ω} {L₀ : ℝ≥0} {J : ℕ}
  (g : FieldRows P F q H a K A h v₀ hh J T L₀)

theorem FieldRows.read (hk : 0 < K) (hj : h = s J) (sm : h ≤ 1/8)
    (s : Bool) (i : labels h) :
    (g.d s i).KilledAt PathR :=
  (real_calendar_cut (δ:=g.ν s i (g.d s i).t) (ν:=g.ν s i) hk hj sm (g.ball s i) (ae_of_all _ fun _ => rfl)
    (g.sup s i) (g.mass s i) (g.pair s i)).1

theorem FieldRows.initial (hk : 0 < K) (hj : h = s J) (sm : h ≤ 1/8) (i : labels h) :
    StartReading (g.d true i) (g.δ i) coord Wiener J :=
  initial_restricted (ν:=g.ν true i) (hj ▸ sm) hk (g.ball true i) (g.entry i)
    (g.pair true i 2 ⟨(g.d true i).time,le_rfl⟩ (g.d true i).t ⟨le_rfl,(g.d true i).time⟩)

def FieldRows.rows (hk : 0 < K) (hj : h = s J) (sm : h ≤ 1/8) :
    Rows.{u,0} P F q H a K A h v₀ hh :=
  ⟨g.d,g.time,g.centre,fun s i => ⟨PathR,g.read hk hj sm s i⟩,g.weights⟩

def FieldRows.opening {E : Type} [MeasurableSpace E] (X : Paths.Process Ω)
    (fut : ℝ≥0 → Ω → E) (k b p₀ : ℝ) : Prop :=
    ∀ i, let p := g.d true i
      let δ := g.δ i
      (∃ η : Ω → Ω, EditsAt p (g.d false i) X fut (T i) η δ b) ∧
      (∀ᵐ z ∂P.restrict p.cut, Profile p.x k A h (δ z) (X p.t z)) ∧
      (∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] z)

def FieldRows.white (W : WhiteNoise P F) (hq : 2 < q) (hk : 0 < K) (C : ℝ) : Prop :=
  (∀ s i c V (me : MeasurableSet ((g.d s i).success c V)),
      FarPair.OnWalsh ((g.d s i).label C hq hk hh me) W) ∧
    ∀ (i : labels h) j, let B := DS5.Grid.box (i.val.1-h) i.val.2 h
          ∀ᵐ z ∂P.restrict (g.d true i).cut,
            whiteCode W (T i z) j = whiteCode W z j +
              volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)

def FieldRows.marked (M : MarkedPRM j P F) (hq : 2 < q) (hk : 0 < K) (C B₀ : ℝ) : Prop :=
  (∀ s i c V (me : MeasurableSet ((g.d s i).success c V)),
      FarPair.OnStable ((g.d s i).label C hq hk hh me) M) ∧
    ∀ i, ∀ᵐ z ∂P.restrict (g.d true i).cut, ∃ p p' : Point,
      p.2.2 ≤ B₀ * h ^ (3/(2*j.val)) ∧ p'.2.2 ≤ B₀ * h ^ (3/(2*j.val)) ∧
      M.N (T i z) + Measure.dirac p = M.N z + Measure.dirac p'

#print axioms FieldRows.read
#print axioms FieldRows.initial
#print axioms FieldRows.rows
end DS5.RealRows
