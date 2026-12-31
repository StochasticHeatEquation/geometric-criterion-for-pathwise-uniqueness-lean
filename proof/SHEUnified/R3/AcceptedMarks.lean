import SHEUnified.R3.GlobalMean
import SHEUnified.CoordinateTransfer

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {V W : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω} {f : ℤ → ℝ}

/-- Unstopped arrivals. A mark consists of the site, time, mass and
threshold. The rate uses the pre-jump state at the mark's own time. -/
def acceptedMarks (L : Model D) (N : ℤ → Ω → Measure Raw)
    (W : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Set (ℤ × Raw) :=
  {a | a.1 ∈ D ∧ 1 ≤ N a.1 ω {a.2} ∧ 0 < a.2.1 ∧ L.ε ≤ a.2.2.1 ∧
    0 < a.2.2.2 ∧ a.2.2.2 ≤ L.l * L.e a.1 * (W (a.2.1,ω) a.1) ^ L.α}

theorem window_arrivals (ok : legal L T (positive (window T N)) ω)
    (W : ℝ≥0 × Ω → ℤ → ℝ) :
    arrivals L (window T N) (fun _ => ↑T) W ω =
      {p ∈ acceptedMarks L N W ω | p.2.1 ≤ T} := by
  ext a
  constructor
  · rintro ⟨hi,hm,ha,hq⟩
    have hp : (⟨a.1,hi⟩,a.2) ∈ points D (positive (window T N)) ω := by
      change 1 ≤ positive (window T N) a.1 ω {a.2}
      rwa [positive_atom _ _ _ ha]
    obtain ⟨ht,hz⟩ := ok _ hp
    refine ⟨⟨hi,(window_atom.mp hm).1,ht.1,hz,ha,?_⟩,ht.2⟩
    simpa only [ite_eq_left (And.intro ht.1 (WithTop.coe_le_coe.mpr ht.2))] using hq
  · rintro ⟨⟨hi,hm,ht,_,ha,hq⟩,hle⟩
    refine ⟨hi,window_atom.mpr ⟨hm,hle⟩,ha,?_⟩
    simpa only [ite_eq_left (And.intro ht (WithTop.coe_le_coe.mpr hle))] using hq

/-- The physical accepted atoms are simple, including across sites. -/
theorem marks_simple (s : InjOn time (points D (positive N) ω))
    (L : Model D) (W : ℝ≥0 × Ω → ℤ → ℝ) :
    InjOn (fun a => a.2.1) (acceptedMarks L N W ω) := by
  have point (a) (ha : a ∈ acceptedMarks L N W ω) :
      (⟨a.1,ha.1⟩,a.2) ∈ points D (positive N) ω := by
    change 1 ≤ positive N a.1 ω {a.2}
    rw [positive_atom _ _ _ ha.2.2.2.2.1]
    exact ha.2.1
  intro a ha b hb eq
  have he := s (point a ha) (point b hb) (congrArg NNReal.toReal eq)
  exact congrArg untag he

/-- A deterministic description of the global fields on one window.
All regularity assertions are about the actual, unstopped fields. -/
structure WindowLaw (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (f : ℤ → ℝ)
    (V W : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop where
  init : ∀ i ∈ D, V (0,ω) i = f i
  bound : ∃ R : ℝ, ∀ r ≤ T, mass L (V (r,ω)) < R
  left : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, Tendsto (fun t => V (t,ω) i) (𝓝[<] r) (𝓝 (W (r,ω) i))
  coords : Coordinates L T (window T N) (fun _ => ↑T) V W ω
  changes : Dual.changes L (window T N) (fun _ => ↑T) V W ω
  ok : legal L T (positive (window T N)) ω
  finite : {p ∈ acceptedMarks L N W ω | p.2.1 ≤ T}.Finite

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {A : LayerFamily L P F N f} {k : ℕ → ℕ}

theorem piece_law {j : ℕ} (h : StableRecord A k ω) (p : Piece A T j ω) :
    WindowLaw L T N f (diagonalPost A k) (diagonalPre A k) ω := by
  obtain ⟨post,pre⟩ := diagonal_matches h.1 h.2 p
  have out (r) (i) (hi : i ∉ D) : diagonalPost A k (r,ω) i = diagonalPre A k (r,ω) i := by
    obtain ⟨hv,hw⟩ := diagonal_outside A k (r,ω) hi
    exact hv.trans hw.symm
  refine ⟨fun i hi => (post 0 zero_le i hi).trans (p.init i hi),?_,
    horizon_left p.safe ((A.chain T j).left ω) post pre,
    horizon_coordinates p.coords p.ok p.safe post pre,
    horizon_changes p.safe p.changes post pre out,p.ok,?_⟩
  · refine ⟨A.R j,?_⟩
    intro r hr
    have he : mass L (diagonalPost A k (r,ω)) = mass L (A.X T j (r,ω)) := by
      unfold mass
      apply congrArg (L.l * ·)
      exact Finset.sum_congr rfl (post r hr)
    rw [he]
    exact ((A.chain T j).before ω r ((WithTop.coe_le_coe.mpr hr).trans_lt p.safe)).2
  · rw [← window_arrivals p.ok,horizon_arrivals p.ok p.safe pre]
    exact p.finite

theorem covering_windows (h : StableRecord A k ω) (t : ℝ≥0) :
    ∃ T : ℝ≥0, t < T ∧ WindowLaw L T N f (diagonalPost A k) (diagonalPre A k) ω := by
  obtain ⟨n,hn,hp⟩ := longer_piece h t
  exact ⟨n,hn,piece_law h hp⟩

end SHEUnified.R3
