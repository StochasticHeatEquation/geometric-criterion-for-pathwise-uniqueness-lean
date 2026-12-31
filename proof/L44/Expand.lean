import L44.History
import L44.NoSource

/-! Same-driver enlargement. All conditions on the free solution are on
the supplied process at the actual cuts. No global moment, time-uniform
exceptional set or whole-line uniqueness witness is added. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} 
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


variable {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage} {X Y Z : ℝ≥0 → Law Ω}
    {w : ℝ≥0 → Ω → ℝ → ℝ}

structure RestartData (z : Stage) (U : Set ℝ) (c v : ℝ≥0 → Ω → ℝ → ℝ)
    (Y : ℝ≥0 → Law Ω) : Prop where
  free : Whole (Shift.prm D z.cut) z.length U (later z.cut c) (later z.cut v) (later z.cut Y)
  finite : ∀ η, PairData (restart F z.cut) P z.domain z.length η (Y z.cut) 0 0 →
    FiniteOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c) η (Y z.cut) 0 0

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem next_record (hX : Run D G r z.cut U c u v ξ X Y)
    (hZ : SectionLaw (Shift.prm D z.cut) z.length z.domain U (later z.cut c) w (X z.cut) Z) :
    Record D z U c (appendAt z.cut u w) (appendAt z.cut X Z) := by
  have hp := append_predictable (P := P) hX.pred hZ.full.1
  have hs := append_square hX.square hZ.full.2.1
  refine ⟨step_from_shift D hu hb hc hp hs hZ.reads,?_⟩
  rw [earlier X Z (le_refl z.cut)]
  refine ⟨w,Z,hZ,fun s _ => ?_,fun s ht _ => (after_cut z.cut u w ht).symm⟩
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with e|e
  · subst s
    rw [hZ.starts,add_zero,earlier X Z (le_refl z.cut)]
  exact (after_cut z.cut X Z e).symm

include hu hb hc in
theorem extend (hplan : Plan G r z.cut) (hfit : Fits G z) (ht : 0 < z.length)
    (hY : Adapted F Y) (hX : Run D G r z.cut U c u v ξ X Y)
    (input : RestartData D z U c v Y) :
    ∃ w Z, Run D G (z::r) z.last U c w v ξ Z Y := by
  have hx : Measurable[restart F z.cut 0] (X z.cut) := by
    rw [restart,Shift.const,add_zero]
    exact hX.adapted z.cut
  have hy : Measurable[restart F z.cut 0] (Y z.cut) := by
    rw [restart,Shift.const,add_zero]
    exact hY z.cut
  have supp : onWindow P (X z.cut) z.domain :=
    (hX.supported _ le_rfl).mono fun _ h => h.mono fun x e => hfit.left x e
  have data := empty_data z.length hx hy (hX.measures _ le_rfl) supp
  have hy0 : later z.cut Y 0 = Y z.cut := by simp [later]
  have data' : PairData (restart F z.cut) P z.domain z.length (X z.cut) (later z.cut Y 0) 0 0 :=
    hy0.symm ▸ data
  have hl : Limits (Shift.prm D z.cut) z.domain z.length U (later z.cut c)
      (X z.cut) (later z.cut Y 0) 0 0 :=
    empty_limits (Shift.prm D z.cut) hu hb (later_multiplier z.cut hc)
      z.domain z.length data'.x data'.y
  have hf : FiniteOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c)
      (X z.cut) (later z.cut Y 0) 0 0 := by rw [hy0]; exact input.finite _ data
  obtain ⟨w,Z,hZ,hfield,hmeas⟩ := segment (Shift.prm D z.cut) hu hb (later_multiplier z.cut hc)
    ht data' hf hl input.free
  refine ⟨appendAt z.cut u w,appendAt z.cut X Z,hX.known,append_adapted hX.adapted hZ.adapted,
    (earlier X Z bot_le).trans hX.starts,append_predictable (P := P) hX.pred hZ.full.1,
    append_square hX.square hZ.full.2.1,?_,append_order hX.fields hfield,?_,?_⟩
  · intro t e
    rcases le_or_gt t z.cut with old|now
    · rw [earlier X Z old]
      exact hX.supported _ old
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    rw [after_cut z.cut X Z (by simpa using now : 0 < s)]
    exact (hZ.supported _ (le_of_add_le_add_left e)).mono fun _ h =>
      h.mono fun x hx => (hfit.inside _ ⟨now,e⟩ x).mpr hx
  · intro t e
    rcases le_or_gt t z.cut with old|now
    · rw [earlier X Z old]
      exact hX.measures _ old
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    rw [after_cut z.cut X Z (by simpa using now : 0 < s)]
    exact hmeas _ (le_of_add_le_add_left e)
  intro j hj
  rcases List.mem_cons.mp hj with h|h
  · subst j
    exact next_record D hu hb hc hX hZ
  exact record_append D (hX.segments j h) (hplan.le h) w Z

include hu hb hc in
theorem killed_jump_expanded_realization (hplan : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Adapted F Y)
    (h0 : under P ξ (Y 0)) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (inputs : ∀ z ∈ r, RestartData D z U c v Y) :
    ∃ u X, Run D G r T U c u v ξ X Y := by
  induction hplan with
  | start =>
    refine ⟨0,fun _ => ξ,hx,fun t => hx.mono (F.mono bot_le) le_rfl,rfl,
      measurable_const,ae_of_all _ fun _ => MemLp.zero,?_,?_,?_,?_⟩
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact hs
    · simp [stripOrder,box]
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact h0
    simp
  | @next r z plan ht fit ih =>
    obtain ⟨u,X,g⟩ := ih fun j hj => inputs j (List.mem_cons_of_mem _ hj)
    exact extend D hu hb hc plan fit ht hy g (inputs z List.mem_cons_self)

end Unified.DotTakeover.L44
