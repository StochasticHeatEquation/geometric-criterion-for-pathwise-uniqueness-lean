import Unified.DotTakeover.G04ForecastR17
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2 ArcTest

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {r s t : ℝ≥0} {n k : ℕ} {p : Point} {c : ℝ} {μ : Space}

def Remaining (D : MarkedPRM j P F) (ω : Ω) (c : ℝ) (n : ℕ) (r : ℝ≥0) (μ : Space) :=
  ∃ l : List Point, b.points D ω = b.seq D ω n ++ l ∧
    Future (fun t => b.killed D t ω) (fun t => b.path D t ω) (b.massTime D ω)
      b.α c b.L b.T (endTime b.T (b.stop D) ω) r μ
        (l.map (physicalHit j b.α (b.killed D) ω))

theorem over (hb : b.good) (hp : b.choice D n ω = some p) (hc : b.Clean D ω n)
    (hn : n < b.halt D ω) (hm : b.L ≤ mass (b.postState D n ω))
    (he : ∃ i, b.choice D i ω = none) (c : ℝ) :
    b.Remaining D ω c (n+1) p.1 (b.postState D n ω) := by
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
  apply freeze _ _ _ _ hR hm hτ
  intro t ht
  unfold path
  rw [← e]
  exact b.breach_const D hp hm ht

theorem assemble (hw : GlobalLaw b.α c b.W) (hb : b.good)
    (he : ∃ i, b.choice D i ω = none) (hn : n ≤ b.halt D ω)
    (hr : r ≤ endTime b.T (b.stop D) ω) (hc : b.Clean D ω n) (hm : mass μ < b.L)
    (h : b.Forecast D ω n r μ) :
    b.Remaining D ω c n r μ := by
  have hstop := b.through_stop D hw hb.1 (b.halt_spec D he).1
  have hT : endTime b.T (b.stop D) ω ≤ b.T := min_le_left _ _
  induction hn using Nat.decreasingInduction generalizing r μ with
  | self =>
    refine ⟨[],by rw [List.append_nil]; rfl,?_⟩
    have hτ : b.massTime D ω = ⊤ := by
      have e := b.not_yet D hc
      rw [arr_none D b (b.halt_spec D he).1] at e
      exact top_unique e
    apply ArcTest.last hw _ hr hT hm hτ (fun t ht => h.2.2 t ht)
    intro t ht y
    exact (hstop t (lt_of_le_of_lt bot_le ht.1) ht.2 y).trans
      ((b.limit_eq D (b.halt_spec D he).1 _ _).trans (h.2.1 t ht.1 y))
  | of_succ n hn ih =>
    obtain ⟨p,hp⟩ := (b.halt_spec D he).2 n hn
    have hpR := b.accepted D hb hp
    have ht : r < p.1 := WithTop.coe_lt_coe.mp (h.1.symm.trans_lt (b.chosen D hp).1.1.2)
    have htail : b.Remaining D ω c (n+1) p.1 (b.postState D n ω) := by
      rcases lt_or_ge (mass (b.postState D n ω)) b.L with hlt|hle
      · exact ih hpR.1.2 (b.clean_succ D hc hlt) hlt (b.restart D hw hp hlt)
      exact b.over D hb hp hc hn hle he c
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
    exact ArcTest.join hw hu ht hpR.1.2 hT hm
      ((b.arr D hp).symm.le.trans (b.not_yet D hc)) (b.end_finite D hb.1 ω)
      hx (hb.2.1.le.trans hpR.2) ha hf

theorem realized (hw : GlobalLaw b.α c b.W) (hb : b.good) (hL : mass b.μ < b.L)
    [F.IsRightContinuous] [F.IsComplete P] :
    ∀ᵐ ω ∂P, Future (fun t => b.killed D t ω) (fun t => b.path D t ω) (b.massTime D ω)
      b.α c b.L b.T (endTime b.T (b.stop D) ω) 0 b.μ (b.jumps D ω) := by
  filter_upwards [b.exits D hb] with ω he
  obtain ⟨l,hl,h⟩ := b.assemble D hw hb he (Nat.zero_le _) bot_le
    (fun _ hi => (Nat.not_lt_zero _ hi).elim) hL (b.initial_forecast D hw ω)
  rw [seq,List.nil_append] at hl
  subst l
  exact h

end G04.Dual.Iterate.Data
