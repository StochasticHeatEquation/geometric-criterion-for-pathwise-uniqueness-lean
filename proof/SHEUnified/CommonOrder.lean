import Unified.Theory14.Interlace

open Set Unified.Theory14
open scoped NNReal

namespace SHEUnified

variable {M : Type} {d : ℕ} {S : Scheme d M} {f g : State d}
    {v t : ℝ} {clock : M → ℝ} {flow : ℝ → ℝ → State d →o State d}
    {A B : Set M} {X U Y V : ℝ → State d}

/-- Order of two simulations with possibly different initial vectors and
nested input sets. The induction takes place only at accepted times. -/
theorem ordered_terminal (p : Unified.Theory14.Path S f v clock flow A)
    (q : Unified.Theory14.Path S g v clock flow B)
    (hv : 0 ≤ v) (hfg : f ≤ g) (sub : A ⊆ B) (simple : InjOn clock B) :
    p.state v ≤ q.state v := by
  classical
  let C := p.accepted ∪ q.accepted
  have valid (a : M) (ha : a ∈ C) : a ∈ B ∧ 0 < clock a ∧ clock a ≤ v := by
    rcases Finset.mem_union.mp ha with hp | hq
    · exact ⟨sub (p.valid a hp).1,(p.valid a hp).2⟩
    · exact q.valid a hq
  have go (R : Finset M) (s : ℝ) (hs : 0 ≤ s) (hsv : s ≤ v)
      (le : p.state s ≤ q.state s) (rest : ∀ a, a ∈ R ↔ a ∈ C ∧ s < clock a) :
      p.state v ≤ q.state v := by
    induction R using Finset.strongInductionOn generalizing s with
    | _ R ih =>
      by_cases hn : R.Nonempty
      · obtain ⟨a,ha,hmin⟩ := R.exists_min_image clock hn
        obtain ⟨hac,hsa⟩ := (rest a).mp ha
        obtain ⟨hab,h0,hv'⟩ := valid a hac
        have first (b) (hb : b ∈ C) (hsb : s < clock b) (hba : clock b ≤ clock a) : b = a :=
          simple (valid b hb).1 hab (le_antisymm hba (hmin b ((rest b).mpr ⟨hb,hsb⟩)))
        have advance : p.state (clock a) ≤ q.state (clock a) := by
          rw [p.advance s a hs hsa hv' (fun b hb => first b (Finset.mem_union_left _ hb)),
            q.advance s a hs hsa hv' (fun b hb => first b (Finset.mem_union_right _ hb)),
            ite_eq_left hab]
          have hl := (flow s (clock a)).monotone le
          by_cases h : a ∈ A
          · rw [ite_eq_left h]
            exact S.mono_step a hl
          · rw [ite_eq_right h]
            exact hl.trans (S.le_step a _)
        refine ih _ (Finset.erase_ssubset ha) (clock a) h0.le hv' advance ?_
        intro b
        rw [Finset.mem_erase,rest]
        constructor
        · rintro ⟨hne,hb,hsb⟩
          exact ⟨hb,lt_of_not_ge fun h => hne (first b hb hsb h)⟩
        · rintro ⟨hb,hab'⟩
          exact ⟨fun h => hab'.ne (congrArg clock h.symm),hb,hsa.trans hab'⟩
      · have done (a) (ha : a ∈ C) : clock a ≤ s :=
          le_of_not_gt fun h => hn ⟨a,(rest a).mpr ⟨ha,h⟩⟩
        rw [p.finish s hs hsv (fun a ha => done a (Finset.mem_union_left _ ha)),
          q.finish s hs hsv (fun a ha => done a (Finset.mem_union_right _ ha))]
        exact (flow s v).monotone le
  exact go C 0 le_rfl hv (by rw [p.init,q.init]; exact hfg)
    (fun a => ⟨fun h => ⟨h,(valid a h).2.1⟩,fun h => h.1⟩)

/-- Restriction keeps the endpoint atom when it is accepted. -/
theorem interlaces_prefix (h : Interlaces S f v clock flow A X U) (ht : t ≤ v) :
    Interlaces S f t clock flow A X U where
  init := h.init
  before s a ha hs hsa hat gap :=
    h.before s a ha hs hsa (hat.trans ht) fun b hb hsb hba =>
      gap b ⟨hb.1,hb.2.1,hba.le.trans hat,hb.2.2.2⟩ hsb hba
  jump a ha := h.jump a ⟨ha.1,ha.2.1,ha.2.2.1.trans ht,ha.2.2.2⟩
  quiet s r hs hsr hrt gap :=
    h.quiet s r hs hsr (hrt.trans ht) fun b hb hsb hbr =>
      gap b ⟨hb.1,hb.2.1,hbr.trans hrt,hb.2.2.2⟩ hsb hbr

theorem accepted_prefix (fin : (acceptedSet S v clock A U).Finite) (ht : t ≤ v) :
    (acceptedSet S t clock A U).Finite :=
  fin.subset fun _ h => ⟨h.1,h.2.1,h.2.2.1.trans ht,h.2.2.2⟩

/-- One simultaneous pathwise conclusion for all observation times. -/
theorem interlacing_order (hx : Interlaces S f v clock flow A X U)
    (hy : Interlaces S g v clock flow B Y V) (fx : (acceptedSet S v clock A U).Finite)
    (fy : (acceptedSet S v clock B V).Finite) (hfg : f ≤ g)
    (sub : A ⊆ B) (simple : InjOn clock B) :
    ∀ t ∈ Icc 0 v, X t ≤ Y t := by
  intro t ht
  exact ordered_terminal ((interlaces_prefix hx ht.2).path (accepted_prefix fx ht.2))
    ((interlaces_prefix hy ht.2).path (accepted_prefix fy ht.2)) ht.1 hfg sub simple

/-- A concrete uniqueness statement for paths on overlapping safe layers. -/
theorem interlacing_agreement (hx : Interlaces S f v clock flow A X U)
    (hy : Interlaces S f v clock flow A Y V) (fx : (acceptedSet S v clock A U).Finite)
    (fy : (acceptedSet S v clock A V).Finite) (simple : InjOn clock A) :
    EqOn X Y (Icc 0 v) := by
  intro t ht
  exact le_antisymm (interlacing_order hx hy fx fy le_rfl (Subset.refl A) simple t ht)
    (interlacing_order hy hx fy fx le_rfl (Subset.refl A) simple t ht)

end SHEUnified
