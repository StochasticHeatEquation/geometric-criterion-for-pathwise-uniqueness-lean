import Glue9
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]

abbrev Point (Ω : Type) := (ℝ × Ω) × (ℝ × ℝ)
abbrev cut (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)
abbrev ST (μ : Measure Ω) (T : ℝ) := (clockVol T).prod μ
abbrev space (R : ℝ) := cut (-R) R
abbrev boxVol (μ : Measure Ω) (T R a b : ℝ) := (ST μ T).prod ((space R).prod (cut a b))

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (T R a b : ℝ)
def ch : Coord (boxVol μ T R a b) where
  Y := (ℝ × Ω) × ℝ
  Z := ℝ
  ν := (ST μ T).prod (space R)
  ξ := cut a b
  e u := (u.1.1,u.1.2,u.2)
  mp := measurePreserving_prodAssoc _ _ _

def cx : Coord (boxVol μ T R a b) where
  Y := (ℝ × Ω) × ℝ
  Z := ℝ
  ν := (ST μ T).prod (cut a b)
  ξ := space R
  e u := (u.1.1,u.2,u.1.2)
  mp := ((MeasurePreserving.id (ST μ T)).prod
    (Measure.measurePreserving_swap (μ := cut a b) (ν := space R))).comp
      (measurePreserving_prodAssoc (ST μ T) (cut a b) (space R))

def ct : Coord (boxVol μ T R a b) where
  Y := ℝ × ℝ
  Z := ℝ × Ω
  ν := (space R).prod (cut a b)
  ξ := ST μ T
  e := Prod.swap
  mp := Measure.measurePreserving_swap

def posH (a r : ℝ) := if 0 < r then r else a
theorem posH_pos {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 < posH a r := by
  unfold posH
  split <;> assumption
theorem posH_eq {a r : ℝ} (ha : 0 < a) (hr : r ∈ Icc a b) : posH a r = r :=
  if_pos (ha.trans_le hr.1)
theorem posH_meas : Measurable (posH a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

def atH (a : ℝ) (p : Point Ω) := posH a p.2.2
def lift (φ : ℝ → ℝ → ℝ → ℝ) (p : Point Ω) := φ p.1.1 p.2.1 p.2.2
def win (D : PathData Ω) {a : ℝ} (ha : 0 < a) :=
  P.windowFor D (fun p : Point Ω => p.1.2) (fun p => p.1.1) (atH a) (fun p => p.2.1)
    (fun _ => posH_pos ha _)
def stop (D : PathData Ω) (i : ℕ) (o : Ω) :=
  commonClock D.T (D.Z o) (D.mass o) (D.Aj o) (D.A₂ o) i

theorem event (D : PathData Ω) {a : ℝ} (ha : 0 < a) (i : ℕ) (p : Point Ω)
    (f : Point Ω → ℝ) :
    ((win P D ha).active i).indicator f p =
      if p.1.1 < stop D i p.1.2 then f p else 0 := by
  by_cases h : p.1.1 < stop D i p.1.2
  · exact (Set.indicator_of_mem (show p ∈ (win P D ha).active i from h) f).trans (if_pos h).symm
  exact (Set.indicator_of_notMem (show p ∉ (win P D ha).active i from h) f).trans (if_neg h).symm
end Physical
end Gen.Par
