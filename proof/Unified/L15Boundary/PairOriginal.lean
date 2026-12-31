import Unified.L15Boundary.PairLabel

/-! The grid, deterministic schedules, stopped pairings and common noise
use the original V8 hypotheses. The far-rectangle estimate is applied
inside the proof after selecting one pair, never supplied by the caller. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive
universe u w v

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type v} {q H a K C c h α : ℝ}

/-- One and the same driver serves the whole family, also at equal times.
The Brownian motion used to read a deterministic schedule is separate. -/
def OneDriver (d : ι → FarPair.Label P F q H a K C c h) (α : ℝ) : Prop :=
  (α = 2 ∧ ∃ W : SheTheorem.WhiteNoise P F, ∀ i, FarPair.OnWalsh (d i) W) ∨
  ∃ (δ : Unified.Stable.Index) (_ : δ.val = α) (N : Unified.Stable.MarkedPRM δ P F),
    ∀ i, FarPair.OnStable (d i) N

theorem OneDriver.pair {d : ι → FarPair.Label P F q H a K C c h}
    (driver : OneDriver d α) (i j : ι) : FarPair.ClockPair (d i) (d j) α := by
  rcases driver with ⟨hα,W,all⟩ | ⟨δ,hα,N,all⟩
  · exact Or.inl ⟨hα,W,all i,all j⟩
  · exact Or.inr ⟨δ,hα,N,all i,all j⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem ordered_distance (d : ι → FarPair.Label P F q H a K C c h)
    {t x : ι → ℝ} (ht : ∀ i, ((d i).t : ℝ) = t i)
    (hx : ∀ i, (d i).x = x i) {i j : ι} (order : t i ≤ t j) :
    (d i).t ≤ (d j).t ∧ distance t x i j = FarPair.dist (d i) (d j) := by
  constructor
  · change ((d i).t : ℝ) ≤ ((d j).t : ℝ)
    rwa [ht i, ht j]
  · rw [distance, FarPair.dist, hx i, hx j, ht i, ht j,
      abs_sub_comm (t i), abs_of_nonneg (sub_nonneg.mpr order)]

set_option maxHeartbeats 1400000 in
/-- Literal lattice and endpoint T=2. Both constants are chosen before h,
the probability space, the noise parameter, the measures and the labels.
The success probability, martingale and stopped-pairing data are those of
FarPair.Label, FarPair.Supplied and the single common driver above. -/
theorem original_pair_moment {q H a β K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (hH : a < H) (gap : q*H < β)
    (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ L h₀ : ℝ, 0 < L ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun i : labels h => i.val.1
      let x := fun i : labels h => i.val.2
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (α : ℝ), 1 < α → α ≤ 2 →
        ∀ d : labels h → FarPair.Label P F q H a K C c h,
          (∀ i, ((d i).t : ℝ) = t i) → (∀ i, (d i).x = x i) →
          (∀ i, FarPair.Supplied.{w,u} (d i)) → OneDriver d α →
          (∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
            (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ C * R^β) →
          Integrable (fun z => (∑ i, (d i).b z * (d i).I z)^2) P ∧
          (∫ z, (∑ i, (d i).b z * (d i).I z)^2 ∂P) ≤ L := by
  obtain ⟨A,s,hA,hs,rect⟩ :=
    FarPair.original_far_rectangle_pair.{u,w} hq ha hH hK hC hc
  obtain ⟨L,hL,est⟩ := pair_moment.{u} hC hA.le ha hH hq gap
  refine ⟨L,min 1 s,hL,lt_min zero_lt_one hs,?_⟩
  intro h hh hu
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F fc fr α hα uα d ht hx supplied driver balls
  let t := fun i : labels h => i.val.1
  let x := fun i : labels h => i.val.2
  obtain ⟨small,mesh⟩ := le_min_iff.mp hu
  have data := label_inputs (t := t) (x := x) (β := β) d hh hC ht supplied balls
  have far : FarPairs P t x (fun i => (d i).w) (fun i => (d i).I)
      (fun i => (d i).M 2) (h^a) ((h^a)^(1/(q*H))) (q*H) A := by
    intro i j order sep
    obtain ⟨ord,eq⟩ := ordered_distance (t := t) (x := x) d ht hx order
    rw [eq] at sep ⊢
    exact rect h hh mesh (d i) (d j) (supplied i) (supplied j) ord α hα uα
      (driver.pair i j) sep
  exact est h hh small data far

end SHEUnified.PairFive
