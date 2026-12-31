import Unified.DotTakeover.G04FrozenR24
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

/-- Actual ordered absorbing pieces, with every physical atom retained.
Unlike the summary Future record, this retains the deterministic segment
data required to test each arc against a different smooth function. -/
inductive Interlaced (W : Iterate.Family) (u : Profile) (X : ℝ≥0 → Iterate.Space) (R : ℝ≥0) :
    ℝ≥0 → Iterate.Space → List Hit → Prop
  | last {r : ℝ≥0} {μ : Iterate.Space} (hr : r ≤ R)
      (hu : Segment W μ u r R) (hx : ∀ t ∈ Icc r R, X t = flow W μ (t-r)) :
      Interlaced W u X R r μ []
  | step {r s : ℝ≥0} {μ ν : Iterate.Space} {y z : ℝ} {l : List Hit}
      (hr : r < s) (hs : s ≤ R) (hu : Segment W μ u r s) (hx : Piece W μ X r s)
      (hz : 0 ≤ z) (ha : Atom (flow W μ (s-r)) ν y z)
      (tail : Interlaced W u X R s ν l) :
      Interlaced W u X R r μ (⟨s,y,z⟩ :: l)

namespace Interlaced
variable {W : Iterate.Family} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {r s R : ℝ≥0} {μ : Iterate.Space} {l : List Hit}

theorem initial (h : Interlaced W u X R r μ l) : X r = μ := by
  cases h with
  | last hr hu hx =>
    rw [hx r ⟨le_rfl, hr⟩]
    simp [flow]
  | step hr hs hu hx hz ha tail =>
    rw [hx r ⟨le_rfl,hr⟩]
    simp [flow]

theorem horizon (h : Interlaced W u X R r μ l) : r ≤ R := by
  cases h with
  | last hr _ _ => exact hr
  | step hr hs hu hx hz ha tail => exact hr.le.trans hs

theorem marks (h : Interlaced W u X R r μ l) :
    ∀ i ∈ l, i.s ∈ Ioc (r:ℝ) (R:ℝ) ∧ 0 ≤ i.z := by
  induction h with
  | last => simp
  | @step r s μ ν y z l hr hs hu hx hz ha tail ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨⟨by exact_mod_cast hr,by exact_mod_cast hs⟩,hz⟩
    · obtain ⟨ht,hz'⟩ := ih i hi
      exact ⟨⟨(show (r:ℝ)<s by exact_mod_cast hr).trans ht.1,ht.2⟩,hz'⟩

end Interlaced
end G04.Dual.ArcTest

namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2 ArcTest
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {r s t : ℝ≥0} {n k : ℕ} {p : Point} {c : ℝ} {μ : Space}

def InterlacedRemaining (D : MarkedPRM j P F) (ω : Ω) (n : ℕ) (r : ℝ≥0) (μ : Space) :=
  ∃ l : List Point, b.points D ω = b.seq D ω n ++ l ∧
    Interlaced b.W (fun t => b.killed D t ω) (fun t => b.path D t ω)
      (endTime b.T (b.stop D) ω) r μ (l.map (physicalHit j b.α (b.killed D) ω))

theorem interlaced_over (hb : b.good) (hp : b.choice D n ω = some p) (hc : b.Clean D ω n)
    (hn : n < b.halt D ω) (hm : b.L ≤ mass (b.postState D n ω))
    (he : ∃ i, b.choice D i ω = none) :
    b.InterlacedRemaining D ω (n+1) p.1 (b.postState D n ω) := by
  have e : n+1 = b.halt D ω := by
    apply le_antisymm hn
    by_contra! h
    obtain ⟨q,hq⟩ := (b.halt_spec D he).2 _ h
    rw [zero_after_breach D b hb hm] at hq
    contradiction
  have hτ := b.mass_hit D hc hp hm
  have hR : p.1 = endTime b.T (b.stop D) ω := le_antisymm (b.accepted D hb hp).1.2
    (WithTop.coe_le_coe.mp ((b.end_le D).trans_eq hτ))
  refine ⟨[],by rw [List.append_nil,e]; rfl,?_⟩
  apply Interlaced.last hR.le
  · intro t ht y
    rw [← hR] at ht
    exact (ht.1.not_ge ht.2).elim
  intro t ht
  have htr : t = p.1 := le_antisymm (ht.2.trans hR.symm.le) ht.1
  subst t
  unfold path
  rw [← e,b.breach_const D hp hm le_rfl,tsub_self]
  simp [flow]

theorem interlaced_assemble (hw : GlobalLaw b.α c b.W) (hb : b.good)
    (he : ∃ i, b.choice D i ω = none) (hn : n ≤ b.halt D ω)
    (hr : r ≤ endTime b.T (b.stop D) ω) (hc : b.Clean D ω n) (hm : mass μ < b.L)
    (h : b.Forecast D ω n r μ) :
    b.InterlacedRemaining D ω n r μ := by
  have hstop := b.through_stop D hw hb.1 (b.halt_spec D he).1
  induction hn using Nat.decreasingInduction generalizing r μ with
  | self =>
    refine ⟨[],by rw [List.append_nil]; rfl,Interlaced.last hr ?_ ?_⟩
    · intro t ht y
      exact (hstop t (lt_of_le_of_lt bot_le ht.1) ht.2 y).trans
        ((b.limit_eq D (b.halt_spec D he).1 _ _).trans (h.2.1 t ht.1 y))
    · intro t ht
      exact h.2.2 t ht.1
  | of_succ n hn ih =>
    obtain ⟨p,hp⟩ := (b.halt_spec D he).2 n hn
    have hpR := b.accepted D hb hp
    have ht : r < p.1 := WithTop.coe_lt_coe.mp (h.1.symm.trans_lt (b.chosen D hp).1.1.2)
    have htail : b.InterlacedRemaining D ω (n+1) p.1 (b.postState D n ω) := by
      rcases lt_or_ge (mass (b.postState D n ω)) b.L with hlt|hle
      · exact ih hpR.1.2 (b.clean_succ D hc hlt) hlt (b.restart D hw hp hlt)
      exact b.interlaced_over D hb hp hc hn hle he
    obtain ⟨l,hl,hf⟩ := htail
    refine ⟨p :: l,?_,?_⟩
    · rw [hl,seq,hp,Option.toList_some,List.append_assoc,List.singleton_append]
    have eq (t : ℝ≥0) (ht : t ∈ Ioc 0 p.1) : b.killed D t ω = b.stageField D n t ω := by
      funext y
      exact (hstop t ht.1 (ht.2.trans hpR.1.2) y).trans
        (b.before_next D (by rw [arr D b hp]; exact WithTop.coe_le_coe.mpr ht.2) y)
    have hu : Segment b.W μ (fun t => b.killed D t ω) r p.1 := by
      intro t ht y
      exact (congrFun (eq t ⟨lt_of_le_of_lt bot_le ht.1,ht.2⟩) y).trans (h.2.1 t ht.1 y)
    have hx : Piece b.W μ (fun t => b.path D t ω) r p.1 := by
      intro t ht
      have he' : (t:WithTop ℝ≥0) < b.arrival D n ω := by
        rw [arr D b hp]; exact WithTop.coe_lt_coe.mpr ht.2
      exact (b.later_path D hn.le he').trans (h.2.2 t ht.1)
    have ha := b.post_atom D hw hp h (eq _ ⟨hpR.1.1,le_rfl⟩)
    exact Interlaced.step ht hpR.1.2 hu hx (hb.2.1.le.trans hpR.2) ha hf

/-- The actual stable source list has a pathwise representation by the
original nonlinear heat arcs, retaining every pre/post state and atom. -/
theorem interlaced_realized (hw : GlobalLaw b.α c b.W) (hb : b.good) (hL : mass b.μ < b.L)
    [F.IsRightContinuous] [F.IsComplete P] :
    ∀ᵐ ω ∂P, Interlaced b.W (fun t => b.killed D t ω) (fun t => b.path D t ω)
      (endTime b.T (b.stop D) ω) 0 b.μ (b.jumps D ω) := by
  filter_upwards [b.exits D hb] with ω he
  obtain ⟨l,hl,h⟩ := b.interlaced_assemble D hw hb he (Nat.zero_le _) bot_le
    (fun _ hi => (Nat.not_lt_zero _ hi).elim) hL (b.initial_forecast D hw ω)
  rw [seq,List.nil_append] at hl
  subst l
  exact h

end G04.Dual.Iterate.Data

namespace G04.Dual.NoJump
open ArcTest Progress
variable {α B : ℝ} {W : Iterate.Family} {μ : Iterate.Space} {T : ℝ≥0}

theorem interlaced_realized (hw : GlobalLaw α 1 W) (ha : 0 < α) (B : ℝ) (T : ℝ≥0) :
    Interlaced W (fun t => density W μ α B T t ()) (fun t => V W μ t ())
      (endTime T (cap T α (density W μ α B T) B) ()) 0 μ [] := by
  refine Interlaced.last bot_le ?_ ?_
  · intro t ht y
    rw [same hw ha] at ht
    simp [density,ht.2]
  · intro t _
    rw [tsub_zero]
    rfl

end G04.Dual.NoJump
#print axioms G04.Dual.ArcTest.Interlaced.initial
#print axioms G04.Dual.ArcTest.Interlaced.horizon
#print axioms G04.Dual.ArcTest.Interlaced.marks
#print axioms G04.Dual.Iterate.Data.interlaced_realized
#print axioms G04.Dual.NoJump.interlaced_realized
