import SHEUnified.R3.DiagonalField

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {f g : ℤ → ℝ}
    {A : LayerFamily L P F N f} {B : LayerFamily L P F N g} {k j : ℕ → ℕ}

/-- This property is stated pathwise to make the quantifier over time
simultaneous. It does not contain a measurability or convergence premise. -/
def StableRecord (A : LayerFamily L P F N f) (k : ℕ → ℕ) (ω : Ω) : Prop :=
  InjOn time (points D (positive N) ω) ∧ ∀ᶠ n : ℕ in atTop, Piece A n (k n) ω

theorem stable_record [IsProbabilityMeasure P] (C : CommonDriver L P F N)
    (A : LayerFamily L P F N f) : ∃ k, ∀ᵐ ω ∂P, StableRecord A k ω :=
  diagonal_pieces C A

theorem longer_piece {ω : Ω} (h : StableRecord A k ω) (T : ℝ≥0) :
    ∃ n : ℕ, T < (n : ℝ≥0) ∧ Piece A n (k n) ω := by
  obtain ⟨b,hb⟩ := exists_nat_gt T
  obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop b).and h.2).exists
  exact ⟨n,hb.trans_le (Nat.cast_le.mpr hn),hp⟩

/-- The two global fields may be built by completely different choices
of levels. Neither comparison nor equality of stopping times is assumed. -/
theorem global_order {ω : Ω} (ha : StableRecord A k ω) (hb : StableRecord B j ω)
    (hfg : ∀ i ∈ D, f i ≤ g i) (r : ℝ≥0) (i : ℤ) :
    diagonalPost A k (r,ω) i ≤ diagonalPost B j (r,ω) i := by
  by_cases hi : i ∈ D
  · obtain ⟨a,hta,hpa⟩ := longer_piece ha r
    obtain ⟨b,htb,hpb⟩ := longer_piece hb r
    rw [(diagonal_matches ha.1 ha.2 hpa).1 r hta.le i hi,
      (diagonal_matches hb.1 hb.2 hpb).1 r htb.le i hi]
    exact trace_order hpa.path hpb.path ha.1 hfg r hta.le htb.le i hi
  · rw [(diagonal_outside A k _ hi).1,(diagonal_outside B j _ hi).1] <;> exact le_rfl

/-- Evaluate the same adapted process at every fixed real time, not just
at the terminal times of the increasing diagonal. The successful levels
at this time can be a different subsequence for each time. -/
theorem global_mean [IsProbabilityMeasure P] (C : CommonDriver L P F N)
    (h : ∀ᵐ ω ∂P, StableRecord A k ω) (T : ℝ≥0) :
    Integrable (fun ω => mass L (diagonalPost A k (T,ω))) P ∧
    (∫ ω, mass L (diagonalPost A k (T,ω)) ∂P) ≤ mass L f := by
  let E (n : ℕ) := {ω | A.τ T n ω ≤ (T : WithTop ℝ≥0)}
  obtain ⟨pos,exit,_,hm,hp,hi⟩ :=
    layer_budgets (driver_windows C T).2.2.1 (A.chain T) (A.hit T)
  obtain ⟨l,hl⟩ := safe_extraction (E := E) pos A.high exit
  refine safe_fatou (S := fun n ω => mass L (A.X T (l n) (T,ω)))
    (fun n => hm (l n)) (fun n => hp (l n)) (fun n => hi (l n)) ?_
  filter_upwards [h,hl,family_pieces C A T] with ω hs hx ha
  filter_upwards [hx] with n hn
  have ok := ha (l n) (lt_of_not_ge hn)
  have post := (diagonal_matches hs.1 hs.2 ok).1 T le_rfl
  unfold mass
  apply congrArg (L.l * ·)
  exact Finset.sum_congr rfl post

end SHEUnified.R3
