import Unified.Laplace30.OrderMarked

/-! Independent construction targets for the two rows of CappedMild.
Their common strip contains both the continuum active set and every
active cell. The same marked input and large-mark threshold occur in both. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Laplace30.DualOrder
open Unified.Stable Theory12 Theory12.DC30
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {N : MarkedPRM a P F}
    {A : Set ℝ} {ξ γ : ℝ} {ha : Convex ℝ A} {hξ : 0 < ξ} {hg : 0 ≤ γ} {hg' : γ ≤ 1}
    {μ : FiniteMeasure ℝ} {U : Ω → FiniteMeasure ℝ} {S : Strip} {T : ℝ≥0} {k : ℕ}

structure LineRow34 (D : Stable.MarkedPRM a P F) (S : Strip) (μ : FiniteMeasure ℝ)
    (T : ℝ≥0) (A : Set ℝ) (ξ γ : ℝ) (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (U : Ω → FiniteMeasure ℝ) (k : ℕ) where
  f : ℝ≥0 → Ω → ℝ → ℝ
  p : PredictableField F f
  i : MemLp (frame T f) 2 (planeNoise P)
  continuum : FreeRow D S (show 0 < (k:ℝ)+1 by positivity) μ T (frame T f)
    (emit A ξ γ loc (frame T f))
  continuumRead : ∀ (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (U ω) = (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂μ) +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (line_meas T g) (line_bound T g) (coef_pred ha measurable_id p)
        (coef_mem ha hξ hg hg' measurable_id p i) ω

structure MeshRow34 (D : Stable.MarkedPRM a P F) (S : Strip) (μ : FiniteMeasure ℝ)
    (T : ℝ≥0) (A : Set ℝ) (ξ γ : ℝ) (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (k : ℕ) where
  Y : JumpGrid Ω
  capped : ∀ n, After (markedModel A (Nat.succ_pos (n+1)) hξ hg hg') D (fun _ => 0)
    (T+T) ((k:ℝ)+1) (fun _ => seed (n+2) μ) (Y n)
  u : ℕ → ℝ≥0 → Ω → ℝ → ℝ
  pn : ∀ n, PredictableField F (u n)
  j : ∀ n, MemLp (frame T (u n)) 2 (planeNoise P)
  discrete : ∀ n, GridRow D S (show 0 < (k:ℝ)+1 by positivity) μ (n+2) T
    (frame T (u (n+1))) (emit A ξ γ (midpoint (n+2) ∘ loc) (frame T (u (n+1))))
  meshRead : ∀ n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, 
    observe g (cellMeasure (Nat.succ_pos (n+1)) (Y n ω T)) = factor (n+2) T μ g +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (grid_meas (n+1) T g) (grid_bound (n+1) T g)
        (coef_pred ha (midpoint_meas (n+2)) (pn (n+1)))
        (coef_mem ha hξ hg hg' (midpoint_meas (n+2)) (pn (n+1)) (j (n+1))) ω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem matching_rows :
    Nonempty (CappedMild N S μ T A ξ γ ha hξ hg hg' U k) ↔
      Nonempty (LineRow34 N S μ T A ξ γ ha hξ hg hg' U k) ∧
      Nonempty (MeshRow34 N S μ T A ξ γ ha hξ hg hg' k) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨⟨⟨r.f,r.p,r.i,r.continuum,r.continuumRead⟩⟩,
      ⟨⟨r.Y,r.capped,r.u,r.pn,r.j,r.discrete,r.meshRead⟩⟩⟩
  · rintro ⟨⟨c⟩,⟨g⟩⟩
    exact ⟨⟨g.Y,g.capped,c.f,g.u,c.p,g.pn,c.i,g.j,c.continuum,g.discrete,
      g.meshRead,c.continuumRead⟩⟩

variable {b : Fixed a.val} {ok : Admissible a.val γ} {V : FiniteMeasure ℝ → Paths.Process Ω}

def StripsFor (b : Fixed a.val) (ok : Admissible a.val γ) (T : ℝ≥0) (S : Strip) : Prop :=
  S.T = Ioc 0 T ∧ b.A ⊆ S.B ∧ ∀ n, CoversActive (jumpModel b ok n) S T

theorem strips_for (b : Fixed a.val) (ok : Admissible a.val γ) (T : ℝ≥0) :
    ∃ S : Strip, StripsFor b ok T S := by
  have hg₀ := (div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power
  obtain ⟨R,hR⟩ := covers_all_grids T (b.bounded a.property.2) b.pos hg₀ ok.sub.le
  let S : Strip := { commonStrip T 0 with
    B := R.B ∪ b.A
    mB := R.mB.union b.interval.measurableSet
    fB := (measure_union_le R.B b.A).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr R.fB,(b.bounded a.property.2).measure_lt_top⟩) |>.ne }
  refine ⟨S,rfl,subset_union_right,fun n => ⟨Subset.rfl,?_⟩⟩
  intro i hi
  exact ((hR _ (Nat.succ_pos (n+1))).2 i hi).trans subset_union_left

def LineTask (N : MarkedPRM a P F) (b : Fixed a.val) (ok : Admissible a.val γ)
    (T : ℝ≥0) (V : FiniteMeasure ℝ → Paths.Process Ω) : Prop :=
  ∀ (S : Strip), StripsFor b ok T S → ∀ (μ : FiniteMeasure ℝ) (k : ℕ),
    Nonempty (LineRow34 N S μ T b.A b.ξ γ b.interval.convex b.pos
      ((div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power) ok.sub.le (V μ T) k)

def MeshTask (N : MarkedPRM a P F) (b : Fixed a.val) (ok : Admissible a.val γ)
    (T : ℝ≥0) : Prop :=
  ∀ (S : Strip), StripsFor b ok T S → ∀ (μ : FiniteMeasure ℝ) (k : ℕ),
    Nonempty (MeshRow34 N S μ T b.A b.ξ γ b.interval.convex b.pos
      ((div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power) ok.sub.le k)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem rows_of_tasks (line : LineTask N b ok T V) (mesh : MeshTask N b ok T) :
    MarkedRows N b ok V T := by
  obtain ⟨S,hS⟩ := strips_for b ok T
  intro μ
  exact ⟨S,b.interval.convex,hS.2.2,fun k =>
    matching_rows.mpr ⟨line S hS μ k,mesh S hS μ k⟩⟩

end Unified.Laplace30.DualOrder
