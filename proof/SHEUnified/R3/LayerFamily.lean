import SHEUnified.R3.WindowPath
import SHEUnified.LayerBudget

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {f : ℤ → ℝ}

/-- A collection of separate stopped simulations. Neither comparisons
nor compatibility between the different computations are assumed. -/
structure LayerFamily (L : Model D) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N : ℤ → Ω → Measure Raw) (f : ℤ → ℝ) where
  R : ℕ → ℝ
  τ : ℝ≥0 → ℕ → Ω → WithTop ℝ≥0
  X : ℝ≥0 → ℕ → ℝ≥0 × Ω → ℤ → ℝ
  U : ℝ≥0 → ℕ → ℝ≥0 × Ω → ℤ → ℝ
  high : ∀ b : ℝ, ∃ n, b < R n
  chain : ∀ T n, StoppedChain L T P F (window T N) f (R n) (τ T n) (X T n) (U T n)
  hit : ∀ (T : ℝ≥0) n ω, τ T n ω ≤ (T : WithTop ℝ≥0) → R n ≤ mass L (X T n (T,ω))
  init : ∀ (T : ℝ≥0) n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ T n ω →
    ∀ i ∈ D, X T n (0,ω) i = f i
  coords : ∀ (T : ℝ≥0) n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ T n ω →
    Coordinates L T (window T N) (τ T n) (X T n) (U T n) ω

variable [IsProbabilityMeasure P]

theorem family_exit (C : CommonDriver L P F N) (A : LayerFamily L P F N f) (T : ℝ≥0) :
    (∀ n, 0 < A.R n) ∧
    ∀ n, P.real {ω | A.τ T n ω ≤ (T : WithTop ℝ≥0)} ≤ mass L f / A.R n := by
  have h := layer_budgets (driver_windows C T).2.2.1 (A.chain T) (A.hit T)
  exact ⟨h.1,h.2.1⟩

/-- Choose levels before observing any path. At stage n we simulate up
to time n at a level with exit probability at most 2⁻ⁿ. The estimate
is uniform in the horizon even though the simulations are not nested. -/
theorem safe_diagonal (C : CommonDriver L P F N) (A : LayerFamily L P F N f) :
    ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ((n : ℝ≥0) : WithTop ℝ≥0) < A.τ n (k n) ω := by
  let a (n : ℕ) := (1/2 : ℝ) ^ n
  have hs : Summable a := summable_geometric_of_abs_lt_one (by norm_num)
  choose k hk using (fun n : ℕ => A.high (mass L f / a n))
  let E (n : ℕ) := {ω | A.τ n (k n) ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have bound (n : ℕ) : P (E n) ≤ ENNReal.ofReal (a n) := by
    have ha : 0 < a n := by unfold a; positivity
    obtain ⟨pos,exit⟩ := family_exit C A n
    rw [← ofReal_measureReal (measure_ne_top P (E n))]
    apply ENNReal.ofReal_le_ofReal
    apply (exit (k n)).trans
    rw [div_le_iff₀ (pos (k n)),mul_comm]
    exact ((div_lt_iff₀ ha).mp (hk n)).le
  have hsum : ∑' n, P (E n) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum bound)
  refine ⟨k,?_⟩
  filter_upwards [ae_eventually_notMem (s := E) hsum] with ω h
  exact h.mono fun _ hn => lt_of_not_ge hn

/-- A single successful computation supplies the data to transfer its
drift and jump relations, in addition to the comparison trace. -/
structure Piece (A : LayerFamily L P F N f) (T : ℝ≥0) (n : ℕ) (ω : Ω) : Prop where
  safe : (T : WithTop ℝ≥0) < A.τ T n ω
  path : SafeTrace L T N f (A.X T n) (A.U T n) ω
  ok : legal L T (positive (window T N)) ω
  init : ∀ i ∈ D, A.X T n (0,ω) i = f i
  coords : Coordinates L T (window T N) (A.τ T n) (A.X T n) (A.U T n) ω
  changes : Dual.changes L (window T N) (A.τ T n) (A.X T n) (A.U T n) ω
  finite : (arrivals L (window T N) (A.τ T n) (A.U T n) ω).Finite

theorem family_pieces (C : CommonDriver L P F N) (A : LayerFamily L P F N f) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < A.τ T n ω → Piece A T n ω := by
  have H := (C.axis T).toSite
  apply ae_all_iff.mpr
  intro n
  filter_upwards [trace_from_layer H (A.chain T n) (A.init T n) (A.coords T n),
    H.legal_ae,A.init T n,A.coords T n,(A.chain T n).changes,
    layer_arrivals_finite H (A.chain T n)] with ω h ok init eq ch fin safe
  exact ⟨safe,h safe,ok,init safe,eq safe,ch,fin⟩

theorem diagonal_pieces (C : CommonDriver L P F N) (A : LayerFamily L P F N f) :
    ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, InjOn time (points D (positive N) ω) ∧
      ∀ᶠ n : ℕ in atTop, Piece A n (k n) ω := by
  obtain ⟨k,hk⟩ := safe_diagonal C A
  refine ⟨k,?_⟩
  filter_upwards [common_simple (fun T => (C.axis T).toSite),hk,
    ae_all_iff.mpr fun n : ℕ => family_pieces C A n] with ω h hs all
  exact ⟨h.1,hs.mono fun n hn => all n (k n) hn⟩

end SHEUnified.R3
