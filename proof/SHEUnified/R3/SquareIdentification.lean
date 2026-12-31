import SHEUnified.R3.NonexplosiveDual

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {V W : ChainField Ω} {ω : Ω} {f : ℤ → ℝ}

/-- Identify the marks of a global solution directly. Stopping at the top
element is used only to apply the finite gap equation. -/
theorem full_arrivals (L : Model D) (W : ChainField Ω)
    (ok : ∀ p ∈ points D (positive N) ω, 0 < p.2.1 ∧ L.ε ≤ p.2.2.1) :
    arrivals L N (fun _ => ⊤) W ω = acceptedMarks L N W ω := by
  ext a
  have hs : (a.2.1 : WithTop ℝ≥0) ≤ ⊤ := le_top
  constructor
  · rintro ⟨hi,hm,ha,hq⟩
    have hp : (⟨a.1,hi⟩,a.2) ∈ points D (positive N) ω := by
      change 1 ≤ positive N a.1 ω {a.2}
      rwa [positive_atom _ _ _ ha]
    obtain ⟨ht,hz⟩ := ok _ hp
    refine ⟨hi,hm,ht,hz,ha,?_⟩
    simpa only [ite_eq_left (And.intro ht hs)] using hq
  · rintro ⟨hi,hm,ht,_,ha,hq⟩
    refine ⟨hi,hm,ha,?_⟩
    simpa only [ite_eq_left (And.intro ht hs)] using hq

theorem taken_at_horizon (T : ℝ≥0) (pos : ∀ t, ∀ i ∈ D, 0 ≤ W (t,ω) i)
    (p : Mark D) :
    p ∈ taken L T (points D (positive N) ω) (sample D W ω) ↔
      untag p ∈ acceptedMarks L N W ω ∧ p.2.1 ≤ T := by
  simp only [taken,mem_setOf_eq,sample,time,Real.toNNReal_coe,pack_site (pos p.2.1),
    NNReal.coe_pos,NNReal.coe_le_coe]
  constructor
  · rintro ⟨hp,ht,he,hz,ha,hq⟩
    have hm : 1 ≤ positive N p.1.val ω {p.2} := hp
    rw [positive_atom _ _ _ ha] at hm
    exact ⟨⟨p.1.property,hm,ht,hz,ha,hq⟩,he⟩
  · rintro ⟨⟨_,hm,ht,hz,ha,hq⟩,he⟩
    refine ⟨?_,ht,he,hz,ha,hq⟩
    change 1 ≤ positive N (untag p).1 ω {(untag p).2}
    rwa [positive_atom _ _ _ ha]

/-- This direction is needed to transfer estimates from the concrete
stopped calculations to any solution having the path law of A38. -/
theorem trace_of_global (T : ℝ≥0) (h : GlobalDynamics L N f V W ω)
    (ok : ∀ p ∈ points D (positive N) ω, 0 < p.2.1 ∧ L.ε ≤ p.2.2.1)
    (hv : ∀ t, ∀ i ∈ D, 0 ≤ V (t,ω) i)
    (hw : ∀ t, ∀ i ∈ D, 0 ≤ W (t,ω) i) :
    SafeTrace L T N f V W ω := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => ⊤
  let B := points D (positive N) ω
  let A := taken L T B (sample D W ω)
  have hit (p) : p ∈ A ↔ untag p ∈ acceptedMarks L N W ω ∧ p.2.1 ≤ T :=
    taken_at_horizon T hw p
  have ar : arrivals L N τ W ω = acceptedMarks L N W ω := full_arrivals L W ok
  have co : Coordinates L T N τ V W ω := by
    refine ⟨fun r _ => h.right r,?_,?_⟩
    · intro r hr quiet
      rw [ar] at quiet
      exact h.drift r hr.1 quiet
    · rw [ar]
      exact h.jump
  have gap' {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
      (none : ∀ b ∈ A, s < time b → time b < t → False) :
      gap L s t (sample D V ω s) (sample D W ω t) := by
    apply co.pre_gap (WithTop.coe_lt_top _) (fun r _ => hv r)
      (fun r hr _ => h.left r hr) hs hst ht
    rw [ar]
    intro a ha ha₁ ha₂
    let b : Mark D := (⟨a.1,ha.1⟩,a.2)
    exact none b ((hit b).mpr ⟨ha,NNReal.coe_le_coe.mp (ha₂.le.trans ht)⟩) ha₁ ha₂
  have dyn : Dynamics L T B (pack D f) (sample D V ω) (sample D W ω) := by
    refine ⟨?_,fun s p _ hs hst ht => gap' hs hst ht,?_,?_⟩
    · simp only [sample,Real.toNNReal_zero]
      funext j
      exact congrArg Real.toNNReal (h.init (coord j) (D.orderIsoOfFin rfl j).property)
    · intro p hp i
      simp only [sample,time,Real.toNNReal_coe,pack_site (hv p.2.1),pack_site (hw p.2.1)]
      simpa only [untag,Subtype.val_inj] using h.jump _ ((hit p).mp hp).1 i i.property
    · intro s t hs hst ht quiet
      rcases hst.eq_or_lt with rfl | lt
      · exact trivial_gap _ _ _
      have hg := gap' hs lt ht fun p hp h1 h2 => quiet p hp h1 h2.le
      have hp := hs.trans_lt lt
      have eq : V (t.toNNReal,ω) = W (t.toNNReal,ω) := by
        by_contra ne
        obtain ⟨a,ha,he⟩ := (h.changes _ (Real.toNNReal_pos.mpr hp)).mp ne
        let p : Mark D := (⟨a.1,ha.1⟩,a.2)
        have et : time p = t := (congrArg NNReal.toReal he).trans (Real.coe_toNNReal t hp.le)
        exact quiet p ((hit p).mpr ⟨ha,NNReal.coe_le_coe.mp (et.trans_le ht)⟩)
          (lt.trans_eq et.symm) et.le
      change gap L s t _ (pack D (V (t.toNNReal,ω)))
      rw [eq]
      exact hg
  refine ⟨dyn.interlaces,?_,fun s _ => hv s,fun s hs => h.left s hs.1⟩
  have inj : Function.Injective (untag (D := D)) := by
    intro p q he
    have hsite : (untag p).1 = (untag q).1 := congrArg Prod.fst he
    have hraw : (untag p).2 = (untag q).2 := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext hsite) hraw
  exact ((h.finite T).preimage inj.injOn).subset fun p hp => (hit p).mp hp

end SHEUnified.R3
