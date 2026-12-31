import DS5R16Prices
import DS5R16Index
import DS5R16Ticket
import DS5R16Meshes

/-! An editor only needs the original pointwise constraints. The scalar
    lower bound and the both-sign packing are proved from the literal theorem. -/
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

def Eligible {Ω : Type v} [m : MeasurableSpace Ω] {h : ℝ}
    (F : Filtration ℝ≥0 m) (U : Paths.Process Ω) (w : Label h → Ω → ℝ)
    (k β L b C : ℝ) (N : ℕ) : Prop :=
    (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        (∀ z e R, Real.sqrt h ≤ R → R ≤ 2 →
          ∑ i ∈ Finset.univ.filter (fun i => RectangleScreen.d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          RectangleScreen.zoom h k (x j) V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C


theorem eligible (e : Earned F P U v₀ k β L B c C N) :
    Eligible F U v₀ k β L B C N :=
  ⟨e.1,e.2.1,e.2.2.2⟩

structure Rows (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (q H a K A h : ℝ) (v₀ : Label h → Ω → ℝ) (hh : 0 < h) where
  d : Bool → labels h → Trial P F q H a K A h
  time : ∀ s i, ((d s i).t : ℝ) = i.val.1
  centre : ∀ s i, (d s i).x = i.val.2
  tests : ∀ s i, ∃ Ξ : Type w, (d s i).KilledAt Ξ
  weights : ∀ s i, (d s i).w =ᵐ[P] byLabel hh v₀ i

variable {hh : 0 < h} (d : Rows.{u,w} P F q H a K A h v₀ hh)

theorem Rows.packing (e : Eligible F U v₀ k β L B C N) :
    letI : Fintype (labels h) := (finite_labels hh).fintype
    ∀ s i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
      (∑ j, if distance (fun i : labels h => i.val.1) (fun i => i.val.2) i j ≤ R
        then (d.d s j).w z else 0) ≤ C * R^β := by
  letI : Fintype (labels h) := (finite_labels hh).fintype
  intro s i R hlo hhi
  filter_upwards [ae_all_iff.mpr (d.weights s)] with z hz
  simp_rw [hz]
  exact byLabel_pack hh e.2.2.1 z i R hlo hhi

def Rows.frame (e : Eligible F U v₀ k β L B C N) (hq : 2 < q) (hk : 0 < K)
    (ha : 1 < α) (ha' : α ≤ 2)
    (one : ∀ s c V (me : ∀ i, MeasurableSet ((d.d s i).success c V)),
      OneDriver (fun i => (d.d s i).label C hq hk hh (me i)) α) :
    Stage.{u,w} q H a β K A C hq hk where
  Ω := Ω
  m := m
  P := P
  pr := inferInstance
  F := F
  fc := inferInstance
  rc := inferInstance
  α := α
  hα := ha
  uα := ha'
  h := h
  hh := hh
  d := d.d
  time := d.time
  centre := d.centre
  tests := d.tests
  common := one
  pack := d.packing e

variable {T : labels h → Ω → Ω} {L₀ : ℝ≥0}

def Rows.Density (T : labels h → Ω → Ω) (L₀ : ℝ≥0) : Prop :=
  ∀ i, TestDensity P (d.d true i).cut (T i) L₀ ∧
    (∀ᵐ x ∂P.restrict (d.d true i).cut, (d.d true i).w (T i x) = (d.d true i).w x)

theorem Rows.screen (e : Eligible F U v₀ k β L B C N) (i : labels h) :
    Screen (d.d true i) U k L B C N := by
  obtain ⟨j,rfl⟩ := (labels_bijective hh).2 i
  have ht : (d.d true (label hh j)).t = t j := NNReal.eq (d.time true (label hh j))
  have hx : (d.d true (label hh j)).x = x j := d.centre true (label hh j)
  filter_upwards [d.weights true (label hh j)] with z hz
  rw [read_label] at hz
  rw [ht,hx,hz]
  exact e.2.2.2 j z

theorem Rows.rectangle (pay : Earned F P U v₀ k β L B c C N)
    (den : d.Density T L₀) (hq : 2 < q) (hk : 0 < K)
    (ha : 1 < α) (ha' : α ≤ 2)
    (one : ∀ s c V (me : ∀ i, MeasurableSet ((d.d s i).success c V)),
      OneDriver (fun i => (d.d s i).label C hq hk hh (me i)) α) :
    Rectangle (d.frame (eligible pay) hq hk ha ha' one) T L₀ c := by
  apply rectangle_original (z:=d.frame (eligible pay) hq hk ha ha' one) v₀ pay.2.2.1
  · intro i
    have e := d.weights true (label hh i)
    exact e.trans (Filter.EventuallyEq.of_eq (read_label hh v₀ i))
  · intro i
    exact ⟨(den i).1,(d.weights false i).trans (d.weights true i).symm,(den i).2⟩

#print axioms eligible
#print axioms Rows.frame
#print axioms Rows.screen
#print axioms Rows.rectangle
end DS5.RealRows
