import Unified.L15Boundary.RestartOrder
import Unified.L15Boundary.CutTower

/-! Use the actual upper and lower paths after the edit. The unrestricted
paths exist through elapsed time two even when the killed tests stop at
physical time two. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {d : Trial P F q H a K A h}

def total (x : State) : ℝ := x.toMeasure.real univ

theorem total_add (x y : State) : total (x+y) = total x + total y := by
  change (x.toMeasure + y.toMeasure).real univ = _
  exact measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)

def gapAt (C : Set Ω) (X : Paths.Process Ω) (r : ℝ≥0) (θ η : Ω → Ω) (v : ℝ≥0) (w : Ω) :=
  total (afterCut C X r θ v w) - total (afterCut C X r η v w)

/-- The difference of the two actual exit measures is δ. The last
clause identifies the process used in the moment lemma on the closed
observation interval, with a single exceptional set. -/
structure ExitData (d : Trial P F q H a K A h) (X : Paths.Process Ω) (θ η : Ω → Ω) (δ : Ω → State) (b : ℝ) : Prop where
  difference : ∀ᵐ w ∂P.restrict d.cut, X d.t (θ w) = X d.t (η w) + δ w
  size : ∀ᵐ w ∂P.restrict d.cut, b * h^a ≤ total (δ w) ∧ total (δ w) ≤ A * h^a
  matching : ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-d.t →
    d.M (v+d.t) w = gapAt d.cut X d.t θ η v w

theorem ExitData.order (e : ExitData d X θ η δ b) :
    ∀ᵐ w ∂P.restrict d.cut,
      (X d.t (η w)).toMeasure ≤ (X d.t (θ w)).toMeasure := by
  filter_upwards [e.difference] with w eq
  rw [eq]
  change (X d.t (η w)).toMeasure ≤ (X d.t (η w)).toMeasure + (δ w).toMeasure
  exact Measure.le_iff.mpr (fun B _ => by rw [Measure.add_apply]; exact le_self_add)

theorem ExitData.initial (e : ExitData d X θ η δ b) :
    ∀ᵐ w ∂P, d.M d.t w = d.cut.indicator (fun z => total (δ z)) w := by
  have diff := (ae_restrict_iff' (F.le d.t _ d.mc)).mp e.difference
  filter_upwards [diff,e.matching] with w eq mass
  have atZero := mass 0 bot_le
  rw [zero_add] at atZero
  rw [atZero]
  simp only [gapAt,afterCut_zero,exitAt]
  by_cases hw : w ∈ d.cut
  · simp only [indicator_of_mem hw,eq hw,total_add,add_sub_cancel_left]
  · simp only [indicator_of_notMem hw,sub_self]

theorem ExitData.off (e : ExitData d X θ η δ b) :
    ∀ᵐ w ∂P, w ∉ d.cut → d.M d.t w = 0 := by
  filter_upwards [e.initial] with w eq hw
  exact eq.trans (indicator_of_notMem hw _)

theorem ExitData.bounds (e : ExitData d X θ η δ b) :
    ∀ᵐ w ∂P, w ∈ d.cut → b * h^a ≤ d.M d.t w ∧ d.M d.t w ≤ A * h^a := by
  filter_upwards [e.initial,(ae_restrict_iff' (F.le d.t _ d.mc)).mp e.size] with w eq hw onC
  rw [eq,indicator_of_mem onC]
  exact hw onC

theorem ExitData.lower {c C c₂ p : ℝ} (e : ExitData d X θ η δ b)
    (hb : 0 < b) (hc₂ : 0 < c₂) (hp : 0 < p) (hh : 0 < h)
    (transferred : ∀ᵐ w ∂P, c₂ * d.M d.t w ≤ P[d.hit c C | F d.t] w)
    (starts : ∀ᵐ w ∂P, 0 < d.w w → p ≤ P[d.gate | F (d.t - h.toNNReal)] w) :
    0 < c₂ * b * p ∧ ∀ᵐ w ∂P, 0 < d.w w →
      c₂ * b * p * h^a ≤ P[d.hit c C | F (d.t - h.toNNReal)] w :=
  d.lower_before_cut hc₂ hb hp hh (e.bounds.mono fun _ hw onC => (hw onC).1)
    transferred starts

end SHEUnified.PairFive.Restart
