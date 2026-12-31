import KilledWhitePiece45
import KilledDom45

/-! Construct the actual joined white field and states independently
of the additional two first-moment hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Conv
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable [F.IsComplete P] [F.IsRightContinuous]

structure WhiteRun45 (W : WhiteNoise P F) (G : Set (ℝ≥0 × ℝ))
    (r : List Stage) (T : ℝ≥0) (c u v : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (X Y : ℝ≥0 → Law Ω) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  starts : X 0 = ξ
  pred : PredictableField F u
  supported : ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, (t,x) ∈ G
  fields : Ordered45 P T u v
  measures : ∀ t ≤ T, under P (X t) (Y t)
  segments : ∀ z ∈ r, WhiteCut45 W z c u X

def WhiteRestart45 (W : WhiteNoise P F) (z : Stage)
    (c v : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Law Ω) :=
  ∀ η : Law Ω, Measurable[restart F z.cut 0] η → under P η (Y z.cut) →
    onWindow P η z.domain → ∃ w Z, WhitePiece45 W z c v Y η w Z

theorem extend_white45 (hp : Plan G r z.cut) (hf : Fits G z)
    (g : WhiteRun45 W G r z.cut c u v ξ X Y) (hr : WhiteRestart45 W z c v Y) :
    ∃ u X, WhiteRun45 W G (z::r) z.last c u v ξ X Y := by
  have hx : Measurable[restart F z.cut 0] (X z.cut) := by
    rw [restart,Shift.const,add_zero]
    exact g.adapted z.cut
  have supp : onWindow P (X z.cut) z.domain :=
    (g.supported _ le_rfl).mono fun _ h => h.mono fun x e => hf.left x e
  obtain ⟨w,Z,hZ⟩ := hr _ hx (g.measures _ le_rfl) supp
  refine ⟨appendAt z.cut u w,appendAt z.cut X Z,g.known,append_adapted g.adapted hZ.adapted,
    (earlier X Z bot_le).trans g.starts,append_predictable (P := P) g.pred hZ.pred,
    ?_,append_order g.fields hZ.fields,?_,?_⟩
  · intro t e
    rcases le_or_gt t z.cut with old|now
    · rw [earlier X Z old]
      exact g.supported _ old
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    have hpos : 0 < s := by simpa using now
    rw [after_cut z.cut X Z hpos]
    exact (hZ.support ⟨hpos,le_of_add_le_add_left e⟩).mono fun _ h =>
      h.mono fun x hx => (hf.inside _ ⟨now,e⟩ x).mpr hx
  · intro t e
    rcases le_or_gt t z.cut with old|now
    · rw [earlier X Z old]
      exact g.measures _ old
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    rw [after_cut z.cut X Z (by simpa using now : 0 < s)]
    exact hZ.measures _ (le_of_add_le_add_left e)
  intro j hj
  rcases List.mem_cons.mp hj with h|h
  · subst j
    exact hZ.cut
  exact (g.segments j h).earlier (hp.le h)

theorem expanded_white45 (hp : Plan G r T) (hx : Measurable[F 0] ξ)
    (h0 : under P ξ (Y 0)) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (inputs : ∀ z ∈ r, WhiteRestart45 W z c v Y) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y := by
  induction hp with
  | start =>
    refine ⟨0,fun _ => ξ,hx,fun t => hx.mono (F.mono bot_le) le_rfl,rfl,
      measurable_const,?_,?_,?_,?_⟩
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact hs
    · simp [Ordered45,box]
    · intro t e
      rw [show t = 0 from le_bot_iff.mp e]
      exact h0
    simp
  | @next r z plan _ fit ih =>
    obtain ⟨u,X,g⟩ := ih fun j hj => inputs j (List.mem_cons_of_mem _ hj)
    exact extend_white45 plan fit g (inputs z List.mem_cons_self)

theorem WhiteRun45.square (g : WhiteRun45 W G r T c u v ξ X Y)
    (hv : Square P T univ v) : Square P T univ u :=
  square_of_order g.pred g.fields hv

theorem WhiteRun45.checked (g : WhiteRun45 W G r T c u v ξ X Y)
    (hp : Plan G r T) (pc : PredictableField F c)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) (hr : Root45 P 2 T c v) :
    ∃ A, Checked45 P F (WhiteRead45 W) G r T c u ξ X A := by
  have hs := g.supported 0 bot_le
  rw [g.starts] at hs
  exact hp.white_shifted45 g.segments g.known g.adapted (EventuallyEq.of_eq g.starts)
    hs pc g.pred hi g.fields hr

end Unified.DotTakeover.L44
