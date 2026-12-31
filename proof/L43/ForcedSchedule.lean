import L43.Sequence

/-! Induct on the prescribed order of the same deterministic cuts. -/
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

variable {A : SegmentLaw Ω} {B : GlobalLaw Ω}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem schedule (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (old : ∀ (z : Stage) l, z.last ≤ l → ∀ u X, B z u X → ∀ w Z,
      B z (appendAt l u w) (appendAt l X Z))
    (new : ∀ z ∈ r, ∀ u X w Z,
      A z (X z.cut) w Z → PredictableField F (appendAt z.cut u w) →
      Square P z.last univ (appendAt z.cut u w) →
      B z (appendAt z.cut u w) (appendAt z.cut X Z))
    (pieces : ∀ z ∈ r, Fits G z → ∀ η, Measurable[F z.cut] η →
      under P η (Y z.cut) → onWindow P η z.domain →
      ∃ w Z, Piece F P z A v η Y w Z) :
    ∃ u X, Scheduled F P G r T A B u v ξ X Y := by
  induction plan with
  | start =>
    refine ⟨0,fun _ => ξ,hx,fun t => hx.mono (F.mono bot_le) le_rfl,rfl,
      measurable_const,ae_of_all _ fun _ => MemLp.zero,?_,?_,?_,?_,?_⟩
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact hs
    · simp [stripOrder,box]
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact h0
    · simp
    simp
  | @next r z plan _ fit ih =>
    obtain ⟨u,X,h⟩ := ih (fun j hj => new j (List.mem_cons_of_mem _ hj))
      (fun j hj => pieces j (List.mem_cons_of_mem _ hj))
    have supp : onWindow P (X z.cut) z.domain :=
      (h.supported _ le_rfl).mono fun _ e => e.mono fun x hx => fit.left x hx
    obtain ⟨w,Z,g⟩ := pieces z List.mem_cons_self fit _ (h.adapted z.cut)
      (h.measures _ le_rfl) supp
    exact ⟨_,_,add_piece plan fit h g (fun j hj he => old j z.cut hj u X he w Z)
      (new z List.mem_cons_self u X w Z g.law)⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.schedule
