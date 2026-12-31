import SHEUnified.R3.StrongFamily

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ}

def constantStart (D : Finset ℤ) (b : ℕ) : Start D :=
  ⟨fun _ => (b : ℝ),fun _ _ => Nat.cast_nonneg _⟩

def Dominated (b : ℕ) (x : Start D) : Prop := ∀ i ∈ D, x.val i ≤ (b : ℝ)

theorem constant_dominated (D : Finset ℤ) (b : ℕ) : Dominated b (constantStart D b) :=
  fun _ _ => le_rfl

theorem countable_cover (x : Start D) : ∃ b : ℕ, Dominated b x := by
  obtain ⟨b,hb⟩ := exists_nat_ge (∑ i ∈ D, x.val i)
  exact ⟨b,fun i hi => (Finset.single_le_sum x.property hi).trans hb⟩

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {L : Model D} {N : ℤ → Ω → Measure Raw}

/-- Pass from countably many upper simulations to one event for an
uncountable set of starts. The only comparison required of a scan is
that safety of the upper calculation gives a valid lower piece. -/
theorem synchronize_starts (C : CommonDriver L P F N)
    (A : ∀ (b : ℕ) (x : Start D), Dominated b x → LayerFamily L P F N x.val)
    (init : ∀ b x hx T j ω, ∀ i ∈ D, (A b x hx).X T j (0,ω) i = x.val i)
    (right : ∀ b x hx (T : ℝ≥0) j ω t, ∀ i ∈ D,
      ContinuousWithinAt (fun s => (A b x hx).X T j (s,ω) i) (Ici t) t)
    (lower : ∀ᵐ ω ∂P, ∀ (n b : ℕ) (x : Start D) (hx : Dominated b x) (j : ℕ),
      ((n : ℝ≥0) : WithTop ℝ≥0) <
        (A b (constantStart D b) (constant_dominated D b)).τ n j ω →
      Piece (A b x hx) n j ω) :
    ∃ V W : Start D → ChainField Ω, StrongFamily L P F N V W := by
  choose k hk using (fun b : ℕ =>
    stable_record C (A b (constantStart D b) (constant_dominated D b)))
  choose b hb using (fun x : Start D => countable_cover x)
  let B (x : Start D) := A (b x) x (hb x)
  let j (x : Start D) := k (b x)
  have stable : ∀ᵐ ω ∂P, ∀ x, StableRecord (B x) (j x) ω := by
    filter_upwards [lower,ae_all_iff.mpr hk] with ω hl hall x
    have top := hall (b x)
    refine ⟨top.1,?_⟩
    exact top.2.mono fun n h => hl n (b x) x (hb x) _ h.safe
  exact ⟨_,_,family_from_stable C B j (fun x => init (b x) x (hb x))
    (fun x => right (b x) x (hb x)) stable⟩

end SHEUnified.R3
