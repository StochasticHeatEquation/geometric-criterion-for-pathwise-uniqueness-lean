import Unified.Theory11.AtomicObservation14
import Unified.Theory11.OriginalClock14

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open Unified.Stable Unified.Tail SHEG14.Selected SHEUnified.G20Desc Unified.Theory14.Source
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEG14.V8

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {N : Ω → Measure Point} {H K : ℝ≥0 → Ω → ℝ → E}
    {M J : ℝ≥0 → Ω → E} {T r : ℝ≥0}

/-- No basis, marking, extension, conditional expectation identity or version
on the extended space is an input to this theorem. -/
theorem atomic_bound (hn : 0 < n) (g : Observed (rate n) P F N)
    (h : Pred F H) (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞) (u : VectorLimit P n N H T M) :
    Result P F M H T 2 1 (quadraticConstant 1) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  exact Result.of_estimates le_rfl hf (le_max_right _ _) (quadratic_lt_top 1)
    (u.bound hn g.atom_law h hf b).1

/-- Pull back both reads via a single projection, then project the event of
indistinguishability. The measure on the extension need not be a product. -/
theorem change_on_extension {U ι : Type*} [mU : MeasurableSpace U]
    {R : Measure U} [IsProbabilityMeasure R] {ρ : U → Ω} {F' : Filtration ℝ≥0 mU}
    [F'.IsComplete R] [F'.IsRightContinuous] {a : Index} {D : MarkedPRM a R F'}
    {hn : 0 < n} [Countable ι] {b : HilbertBasis ι ℝ E}
    (d : Projection R P ρ) (c : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (f : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞) (kf : ∀ᵐ x ∂P, clock 2 0 T K x ≠ ∞)
    (i : HilbertRead n P N b H T M) (j : HilbertRead n P N b K T J)
    (e : ∀ᵐ x ∂P, ∀ᵐ z : ℝ × ℝ ∂Unified.Clock.spaceTime T,
      H z.1.toNNReal x z.2 = K z.1.toNNReal x z.2) :
    ∀ᵐ x ∂P, ∀ t, M t x = J t x := by
  apply (d.ae (B:=fun x => ∀ t, M t x = J t x)).mp
  exact change_input (D:=D) (hn:=hn) (up_pred f p) (up_pred f q)
    (up_finite d hf) (up_finite d kf) (extend_read d c i) (extend_read d c j)
    ((d.ae (B:=fun x => ∀ᵐ z : ℝ × ℝ ∂Unified.Clock.spaceTime T,
      H z.1.toNNReal x z.2 = K z.1.toNNReal x z.2)).mpr e)

/-- The two different predictable inputs use exactly the same physical N.
Transport both reads through one marked extension, then descend the single
all-times event, including the part past the horizon. -/
theorem atomic_change (hn : 0 < n) (g : Observed (rate n) P F N)
    (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞) (kf : ∀ᵐ x ∂P, clock 2 0 T K x ≠ ∞)
    (u : VectorLimit P n N H T M) (v : VectorLimit P n N K T J)
    (e : ∀ᵐ x ∂P, ∀ᵐ z : ℝ × ℝ ∂Unified.Clock.spaceTime T,
      H z.1.toNNReal x z.2 = K z.1.toNNReal x z.2) :
    ∀ᵐ x ∂P, ∀ t, M t x = J t x := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  have i := (physical_iff_vector hn g.atom_law p hf b).mpr u
  have j := (physical_iff_vector hn g.atom_law q kf b).mpr v
  obtain ⟨R,hR,D',_,d,c,f⟩ := external_extension hn g.atom_law
  letI : @IsProbabilityMeasure (Ω × Cloud) (ambient R) (completedLaw R) :=
    SHEUnified.G20Desc.completed_probability (P := R)
  letI : (usual (together F rainHistory) R).IsComplete (completedLaw R) :=
    usual_complete (together F rainHistory) R
  have hr : (usual (together F rainHistory) R).IsRightContinuous := inferInstance
  exact change_on_extension (U := Ω × Cloud) (mU := ambient R) (R := completedLaw R)
    (F' := usual (together F rainHistory) R) (ρ := Prod.fst)
    (D := D') (hn := hn) (b := b) d c f p q hf kf i j e

/-- The scales, driving measures and underlying probability spaces can vary
along the sequence. Only the two integrals at the same index share a noise. -/
theorem atomic_replacement {X : ℕ → Type*} [mx : ∀ k, MeasurableSpace (X k)]
    {R : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (R k)]
    {L : ∀ k, Filtration ℝ≥0 (mx k)}
    {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {Z : ∀ k, X k → Measure Point}
    (laws : ∀ k, Observed (rate (s k)) (R k) (L k) (Z k))
    {A B : ∀ k, ℝ≥0 → X k → ℝ → E} {I U : ∀ k, ℝ≥0 → X k → E}
    (p : ∀ k, Pred (L k) (A k)) (q : ∀ k, Pred (L k) (B k))
    (f : ∀ k, ∀ᵐ x ∂R k, clock 2 0 T (A k) x ≠ ∞)
    (g : ∀ k, ∀ᵐ x ∂R k, clock 2 0 T (B k) x ≠ ∞)
    (u : ∀ k, VectorLimit (R k) (s k) (Z k) (A k) T (I k))
    (w : ∀ k, VectorLimit (R k) (s k) (Z k) (B k) T (U k))
    (h : ∀ d : ℝ≥0∞, 0 < d →
      Tendsto (fun k => R k {x | d < clock 2 r T (A k - B k) x}) atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => R k {x | ENNReal.ofReal l < maximum r T (I k - U k) x}) atTop (𝓝 0) := by
  obtain ⟨v,hv,⟨b⟩⟩ := basis_exists E
  letI : Countable v := hv.to_subtype
  exact external_limit (b := b) (r := r) (T := T) (X := X) (R := R) (L := L)
    (Z := Z) (C := fun k (A : Windows (s k)) => countOn (Z k) A.val)
    (A := A) (B := B) (I := I) (U := U) hs
    (fun k => (laws k).atom_law) p q f g
    (fun k => (physical_iff_vector (hs k) (laws k).atom_law (p k) (f k) b).mpr (u k))
    (fun k => (physical_iff_vector (hs k) (laws k).atom_law (q k) (g k) b).mpr (w k)) h hl

variable {ι : Type*} [Countable ι] [F.IsComplete P]

/-- Construction on the original filtration for every physical atomic driver.
Any other Hilbert basis sees precisely the same UCP representatives. -/
theorem atomic_exists (b : HilbertBasis ι ℝ E)
    (hn : 0 < n) (g : Observed (rate n) P F N)
    (h : Pred F H) (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞) :
    ∃ M, Adapted F M ∧ (∀ x, IsCadlag (fun t => M t x)) ∧
      HilbertRead n P N b H T M ∧ VectorLimit P n N H T M ∧
      Result P F M H T 2 1 (quadraticConstant 1) ∧
      ∀ J, VectorLimit P n N H T J → ∀ᵐ x ∂P, ∀ t, M t x = J t x := by
  obtain ⟨M,hm,hc,hi,hu,he,unique⟩ := raw_integral hn g.atom_law h hf b
  exact ⟨M,hm,hc,hi,hu,
    Result.of_estimates le_rfl hf (le_max_right _ _) (quadratic_lt_top 1) he,unique⟩

theorem selected_bound {a : Index} (D : MarkedPRM a P F) (hn : 0 < n)
    (h : Pred F H) (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞)
    {b : HilbertBasis ι ℝ E} (i : HilbertRead n P (noise D hn) b H T M) :
    VectorLimit P n (noise D hn) H T M ∧ Result P F M H T 2 1 (quadraticConstant 1) := by
  have u := (physical_iff_vector hn (real_law D hn) h hf b).mp i
  exact ⟨u,atomic_bound hn (raw_of_counted (real_law D hn)) h hf u⟩

end SHEG14.V8
