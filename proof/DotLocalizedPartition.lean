import DotLocalizedPrices

/-! Split only the initial increment. The lower start for the next
stage agrees with the upper one outside the inner set. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

def amount (A : Set ℝ) (p : States) : ℝ :=
  p.2.toMeasure.real A - p.1.toMeasure.real A

theorem real_le {x y : State} (ord : Along x y) (A : Set ℝ) :
    x.toMeasure.real A ≤ y.toMeasure.real A :=
  ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp ord A)

theorem amount_nn {p : States} (ord : Along p.1 p.2) (A : Set ℝ) :
    0 ≤ amount A p := sub_nonneg.mpr (real_le ord A)

def middle (A : Set ℝ) (p : States) : State :=
  ⟨p.1.toMeasure.restrict A + p.2.toMeasure.restrict Aᶜ,by infer_instance⟩

theorem middle_lower {p : States} {A : Set ℝ} (ha : MeasurableSet A)
    (ord : Along p.1 p.2) : Along p.1 (middle A p) := by
  calc
    p.1.toMeasure = p.1.toMeasure.restrict A + p.1.toMeasure.restrict Aᶜ :=
      (Measure.restrict_add_restrict_compl ha).symm
    _ ≤ _ := add_le_add le_rfl (Measure.restrict_mono_measure ord Aᶜ)

theorem middle_upper {p : States} {A : Set ℝ} (ha : MeasurableSet A)
    (ord : Along p.1 p.2) : Along (middle A p) p.2 := by
  calc
    (middle A p).toMeasure ≤ p.2.toMeasure.restrict A + p.2.toMeasure.restrict Aᶜ :=
      add_le_add (Measure.restrict_mono_measure ord A) le_rfl
    _ = _ := Measure.restrict_add_restrict_compl ha

theorem middle_mass (p : States) {A : Set ℝ} (ha : MeasurableSet A) :
    amount univ (p.1,middle A p) = amount Aᶜ p := by
  change (p.1.toMeasure.restrict A + p.2.toMeasure.restrict Aᶜ).real univ -
    p.1.toMeasure.real univ = p.2.toMeasure.real Aᶜ - p.1.toMeasure.real Aᶜ
  rw [measureReal_add_apply,measureReal_restrict_apply_univ,
    measureReal_restrict_apply_univ,← measureReal_add_measureReal_compl (μ:=p.1.toMeasure) ha]
  ring

structure Located (A : Set ℝ) where
  p : States
  ord : Along p.1 p.2
  outside : p.1.toMeasure.restrict Aᶜ = p.2.toMeasure.restrict Aᶜ

def child {A : Set ℝ} (ha : MeasurableSet A) (p : States) : Located A := by
  classical
  by_cases h : Along p.1 p.2
  · refine ⟨(middle A p,p.2),middle_upper ha h,?_⟩
    change (p.1.toMeasure.restrict A + p.2.toMeasure.restrict Aᶜ).restrict Aᶜ =
      p.2.toMeasure.restrict Aᶜ
    rw [Measure.restrict_add,Measure.restrict_restrict ha.compl,
      Measure.restrict_restrict ha.compl]
    simp
  · exact ⟨(p.2,p.2),le_rfl,rfl⟩

theorem child_of {A : Set ℝ} (ha : MeasurableSet A)
    {p : States} (h : Along p.1 p.2) : (child ha p).p = (middle A p,p.2) := by
  classical
  simp [child,h]

def Subtest (g v : Test) : Prop :=
  ∀ x y : State, Along x y → v.fn y - v.fn x ≤ g.fn y - g.fn x

theorem pay_split {g v : Test} (inc : Subtest g v)
    {x y z : State} (h1 : Along x y) (h2 : Along y z) :
    (payment g v).fn (x,z) ≤
      (g.price x - g.price y) + (payment g v).fn (y,z) := by
  have h3 : Along x z := le_trans h1 h2
  rw [payment_eq g v h3,payment_eq g v h2]
  have h := remote_first (g.fn x) (v.fn y - v.fn x)
    (g.fn y - g.fn x) (v.fn z - v.fn y) (inc x y h1)
  rw [show v.fn y - v.fn x + (v.fn z - v.fn y) = v.fn z - v.fn x by ring,
    show g.fn x + (g.fn y-g.fn x) = g.fn y by ring] at h
  have e : Real.exp (-g.fn x) * loss (g.fn y - g.fn x) = g.price x - g.price y := by
    unfold loss Test.price
    rw [mul_sub,mul_one,← Real.exp_add]
    ring_nf
  rw [e] at h
  exact h

theorem Flow.remote (h : Flow ρ f) {g v : Test} (inc : Subtest g v)
    {x y z : State} (h1 : Along x y) (h2 : Along y z) (t : ℝ≥0) :
    valAt ρ f t (payment g v) (x,z) ≤
      (lap ρ f t g x - lap ρ f t g y) + valAt ρ f t (payment g v) (y,z) := by
  have i1 := (lower g).int (P:=ρ) (states_meas h.meas (x,x) t)
  have i2 := (lower g).int (P:=ρ) (states_meas h.meas (y,y) t)
  have i3 := (payment g v).int (P:=ρ) (states_meas h.meas (y,z) t)
  have i12 : Integrable (fun w => (lower g).fn (states f (x,x) t w) -
      (lower g).fn (states f (y,y) t w)) ρ := i1.sub i2
  unfold lap valAt
  rw [← integral_sub i1 i2,← integral_add i12 i3]
  apply integral_mono_ae ((payment g v).int (states_meas h.meas (x,z) t)) ((i1.sub i2).add i3)
  filter_upwards [h.ordered x y h1,h.ordered y z h2] with w hxy hyz
  exact pay_split inc (hxy t) (hyz t)

end DotIntegrals.Localized
end
