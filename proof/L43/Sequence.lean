import L43.AbsoluteSource

/-! Glue a finite schedule without choosing new driving noises. The initial
batch has already been incorporated into ξ. Only strict positive field times
from a later segment enter the old global filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

abbrev Field (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ
abbrev State (Ω : Type*) := ℝ≥0 → Law Ω
abbrev SegmentLaw (Ω : Type*) := Stage → Law Ω → Field Ω → State Ω → Prop
abbrev GlobalLaw (Ω : Type*) := Stage → Field Ω → State Ω → Prop

structure Scheduled (F : Filtration ℝ≥0 m) (P : Measure Ω) (G : Set (ℝ≥0 × ℝ))
    (r : List Stage) (T : ℝ≥0) (A : SegmentLaw Ω) (B : GlobalLaw Ω)
    (u v : Field Ω) (ξ : Law Ω) (X Y : State Ω) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  starts : X 0 = ξ
  pred : PredictableField F u
  square : Square P T univ u
  supported : ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, (t,x) ∈ G
  fields : stripOrder P T u v
  measures : ∀ t ≤ T, under P (X t) (Y t)
  absolute : ∀ z ∈ r, B z u X
  sections : ∀ z ∈ r, ∃ w Z, A z (X z.cut) w Z ∧ Z 0 =ᵐ[P] X z.cut ∧
    (∀ s, 0 < s → s ≤ z.length → Z s = X (z.cut+s)) ∧
    (∀ s, 0 < s → s ≤ z.length → w s = u (z.cut+s))

structure Piece (F : Filtration ℝ≥0 m) (P : Measure Ω) (z : Stage)
    (A : SegmentLaw Ω) (v : Field Ω) (ξ : Law Ω) (Y : State Ω)
    (w : Field Ω) (Z : State Ω) : Prop where
  law : A z ξ w Z
  start : Z 0 =ᵐ[P] ξ
  adapted : Adapted (restart F z.cut) Z
  pred : PredictableField (restart F z.cut) w
  square : Square P z.length univ w
  supp : ∀ s ≤ z.length, onWindow P (Z s) z.domain
  fields : stripOrder P z.length w (rel z.cut v)
  measures : ∀ s ≤ z.length, under P (Z s) (Y (z.cut+s))

variable {A : SegmentLaw Ω} {B : GlobalLaw Ω} {w : Field Ω} {Z : State Ω}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem add_piece (plan : Plan G r z.cut) (fit : Fits G z)
    (h : Scheduled F P G r z.cut A B u v ξ X Y) (g : Piece F P z A v (X z.cut) Y w Z)
    (old : ∀ j, j.last ≤ z.cut → B j u X → B j (appendAt z.cut u w) (appendAt z.cut X Z))
    (new : PredictableField F (appendAt z.cut u w) →
      Square P z.last univ (appendAt z.cut u w) →
      B z (appendAt z.cut u w) (appendAt z.cut X Z)) :
    Scheduled F P G (z::r) z.last A B (appendAt z.cut u w) v ξ (appendAt z.cut X Z) Y := by
  have hp := append_predictable (P := P) h.pred g.pred
  have hs := append_square h.square g.square
  refine ⟨h.known,append_adapted h.adapted g.adapted,(earlier X Z bot_le).trans h.starts,hp,hs,
    ?_,append_order h.fields g.fields,?_,?_,?_⟩
  · intro t e
    rcases le_or_gt t z.cut with past|now
    · rw [earlier X Z past]
      exact h.supported _ past
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    rw [after_cut z.cut X Z (by simpa using now : 0 < s)]
    exact (g.supp _ (le_of_add_le_add_left e)).mono fun _ p =>
      p.mono fun x hx => (fit.inside _ ⟨now,e⟩ x).mpr hx
  · intro t e
    rcases le_or_gt t z.cut with past|now
    · rw [earlier X Z past]
      exact h.measures _ past
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    rw [after_cut z.cut X Z (by simpa using now : 0 < s)]
    exact g.measures _ (le_of_add_le_add_left e)
  · intro j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j
      exact new hp hs
    exact old j (plan.le e) (h.absolute j e)
  intro j hj
  rcases List.mem_cons.mp hj with e|e
  · subst j
    rw [earlier X Z (le_refl z.cut)]
    exact ⟨w,Z,g.law,g.start,fun _ ht _ => (after_cut z.cut X Z ht).symm,
      fun _ ht _ => (after_cut z.cut u w ht).symm⟩
  have ht := plan.le e
  obtain ⟨w',Z',law,h0,h1,h2⟩ := h.sections j e
  rw [earlier X Z (le_self_add.trans ht)]
  refine ⟨w',Z',law,h0,fun s hp' he => ?_,fun s hp' he => ?_⟩
  · rw [earlier X Z ((add_le_add_right he j.cut).trans ht)]
    exact h1 s hp' he
  rw [earlier u w ((add_le_add_right he j.cut).trans ht)]
  exact h2 s hp' he

end Unified.Theory11.Restart43
