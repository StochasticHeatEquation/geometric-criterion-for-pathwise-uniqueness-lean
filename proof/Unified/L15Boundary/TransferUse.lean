import Unified.L15Boundary.DirectDetection

/-! Use one selection of the success-transfer constants over a family
of permitted meshes, regularizations, probability spaces and both signs.
The family is arbitrary. No pointwise reselection of the lower bound. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w v

/-- The common restarting experiment for a mesh.  The two signs are false
and true.  In the driver assertion, the event only changes the success
indicator. The stopped integrands and the measured pairings do not use it. -/
structure Stage (q H a β K A D : ℝ) (hq : 2 < q) (hk : 0 < K) where
  Ω : Type u
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [fc : F.IsComplete P]
  [rc : F.IsRightContinuous]
  α : ℝ
  hα : 1 < α
  uα : α ≤ 2
  h : ℝ
  hh : 0 < h
  d : Bool → labels h → Trial P F q H a K A h
  time : ∀ s i, ((d s i).t : ℝ) = i.val.1
  centre : ∀ s i, (d s i).x = i.val.2
  tests : ∀ s i, ∃ Ξ : Type w, (d s i).KilledAt Ξ
  common : ∀ s c C (me : ∀ i, MeasurableSet ((d s i).success c C)),
    OneDriver (fun i => (d s i).label D hq hk hh (me i)) α
  pack :
    letI : Fintype (labels h) := (finite_labels hh).fintype
    ∀ s i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
      (∑ j, if distance (fun i : labels h => i.val.1) (fun i => i.val.2) i j ≤ R
        then (d s j).w z else 0) ≤ D * R^β

variable {q H a β K A D : ℝ} {hq : 2 < q} {hk : 0 < K}

/-- Precisely the measurable event and both conditional inequalities of
success-transfer at u = 2 - t_e. The initial mass m is M(t_e), including
its zero extension off the starting event. -/
def Stage.transfer (E : Stage.{u,w} q H a β K A D hq hk) (c₁ C₁ c₂ C₂ : ℝ) : Prop :=
  letI := E.m
  letI := E.pr
  ∀ s i, MeasurableSet ((E.d s i).success c₁ C₁) ∧
    ∀ᵐ z ∂E.P,
      let r := E.d s i
      c₂ * r.M r.t z ≤ E.P[r.hit c₁ C₁ | E.F r.t] z ∧
      E.P[r.hit c₁ C₁ | E.F r.t] z ≤ C₂ * r.M r.t z

def Stage.both (E : Stage.{u,w} q H a β K A D hq hk) (c₁ C₁ L : ℝ) : Prop :=
  letI := E.m
  letI := E.pr
  letI : Fintype (labels E.h) := (finite_labels E.hh).fintype
  ∀ s : Bool,
    Integrable (fun z => (∑ i, (E.d s i).w z / E.h^a * (E.d s i).hit c₁ C₁ z)^2) E.P ∧
    (∫ z, (∑ i, (E.d s i).w z / E.h^a * (E.d s i).hit c₁ C₁ z)^2 ∂E.P) ≤ L

set_option maxHeartbeats 2400000 in
/-- Keep the same four constants on the original family. The transfer
inequalities are retained for the separate lower first-moment argument.
Only measurability of their event and positivity of c₁ are needed for
the second moment. -/
theorem detection_moment_of_success_transfer {ι : Type v}
    (ha : 0 < a) (hH : a < H) (gap : q * H < β)
    (E : ι → Stage.{u,w} q H a β K A D hq hk)
    (st : ∃ c₁ C₁ c₂ C₂ s : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < s ∧
      ∀ j, (E j).h < s → (E j).transfer c₁ C₁ c₂ C₂) :
    ∃ c₁ C₁ c₂ C₂ L δ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧
      ∀ j, (E j).h ≤ δ → (E j).transfer c₁ C₁ c₂ C₂ ∧ (E j).both c₁ C₁ L := by
  obtain ⟨c₁,C₁,c₂,C₂,s,hc,hC,hc',hC',hs,all⟩ := st
  obtain ⟨L,r,hL,hr,small,applyMoment⟩ :=
    detection_moment.{u,w} (A := A) (D := D) hq ha hH gap hk hc
  refine ⟨c₁,C₁,c₂,C₂,L,min r (s/2),hc,hC,hc',hC',hL,
    lt_min hr (half_pos hs),(min_le_left ..).trans small,?_⟩
  intro j hj
  obtain ⟨le,lt⟩ := le_min_iff.mp hj
  have out := all j (lt_of_le_of_lt lt (half_lt_self hs))
  refine ⟨out,?_⟩
  let X := E j
  letI := X.m
  letI := X.pr
  letI := X.fc
  letI := X.rc
  letI : Fintype (labels X.h) := (finite_labels X.hh).fintype
  intro sign
  exact applyMoment X.h X.hh le X.α X.hα X.uα C₁ (X.d sign)
    (X.time sign) (X.centre sign) (X.tests sign) (fun i => (out sign i).1)
    (X.common sign c₁ C₁ (fun i => (out sign i).1)) (X.pack sign)

end SHEUnified.PairFive.Repair
