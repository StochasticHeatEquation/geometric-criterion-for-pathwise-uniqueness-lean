import L44.Entry
import L43.Order

/-! Specialize the L43 comparison of two original insertion tables
to the empty tables. This supplies a same-driver restart by a second
route, using only the precise lower cutoffs in L43.PriorComparison.
The right solution already exists on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


open Unified.Theory11.BandClosure

variable {Y : ℝ≥0 → Law Ω}

def EmptyComparison (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (L : ℝ) (ξ ν : Law Ω) : Prop :=
  let B := noneInserted F
  NeedsPrior D I T U c L ξ B ∧ NeedsPositive D T U c L ν B ∧
    NeedsPositive D T U c L (fun ω => measure_excess (ξ ω) (ν ω)) (residualInserts B B)

omit [IsProbabilityMeasure P] in
theorem empty_start (O : Option (ℝ × ℝ)) (ξ : Law Ω) (T s : ℝ≥0) :
    givenStart (T := T) O ξ (.inserted .empty (noneInserted F)) s =
      densityStart s (stableTest O s) ξ 0 := by
  funext φ ω
  simp [givenStart,givenValue,impulseRead,densityStart,sourceRead,Finset.univ_eq_empty]

omit [IsProbabilityMeasure P] in
theorem empty_left (I : ℝ × ℝ) (ξ : Law Ω) (T : ℝ≥0) :
    givenField (T := T) (some I) ξ (.inserted .empty (noneInserted F)) =
      (openInterval I).initial Wiener ξ + (openInterval I).source Wiener 0 := by
  funext ω p
  simp [givenField,beforeInput,Theory10.Window.source,Finset.univ_eq_empty]
  rfl

omit [IsProbabilityMeasure P] in
theorem empty_right (ξ : Law Ω) (T : ℝ≥0) :
    givenField (T := T) none ξ (.inserted .empty (noneInserted F)) =
      startFlow ξ + sourceFlow 0 := by
  funext ω p
  simp [givenField,beforeInput,sourceFlow,Finset.univ_eq_empty,free_start_kernel,startFlow]

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem segment_of_prior (data : PairData F P I T ξ (Y 0) 0 0)
    (hn : ∀ s ω y, 0 ≤ c s ω y) (cmp : EmptyComparison D I T U c L ξ (Y 0))
    (whole : Whole D T U c v Y) :
    ∃ u X, SectionLaw D T I U c u ξ X ∧ stripOrder P T u v ∧
      ∀ s ≤ T, under P (X s) (Y s) := by
  let B := noneInserted F
  have hbnd : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧
      (p.2 ∉ U → c p.1 ω p.2 = 0) := ae_of_all _ fun ω => ae_of_all _ fun p =>
    ⟨hn _ _ _,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc.bound p.1 ω p.2),
      hc.supp _ _ _⟩
  have same : SameCoefficient P T univ c U c := by
    filter_upwards with ω
    filter_upwards with p
    by_cases e : p.2 ∈ U
    · simp [spatial_value,e]
    simp [spatial_value,e,hc.supp p.1 ω p.2 e]
  have ord : OrderedImpulses P T B B := ae_of_all _ fun _ _ _ _ => le_rfl
  obtain ⟨u,w,X,Z,killed,free,ho⟩ := inserted_order_of_bands D hu hb B B I hc.pred hc.nonneg
    hbnd data.x data.y (ae_of_all _ fun _ i => Fin.elim0 i) data.start ord cmp.1 cmp.2.1 cmp.2.2
  have hw := full_mark_transport D hu hc.pred hc.pred (same_coefficient_symm same) whole.full
  rw [← empty_right (F := F)] at hw
  have he := free.2.2.2.2.2 T le_rfl v ⟨hw.1,hw.2.1,hw.2.2 T le_rfl⟩
  have hz (s : ℝ≥0) (hs : 0 < s) (ht : s ≤ T) : Z s =ᵐ[P] Y s := by
    apply he.2 s ht
    rw [empty_start]
    exact full_formula_transport D hu MeasurableSet.univ (fun _ hφ => heatTest_meas s hφ)
      hc.pred hc.pred whole.full.1 (same_coefficient_prefix (same_coefficient_symm same) ht)
        (whole.reads s hs ht)
  have hx := killed.2.1
  rw [empty_left] at hx
  let W := fun s : ℝ≥0 => if s = 0 then ξ else X s
  have w0 : W 0 = ξ := by simp [W]
  have w1 {s : ℝ≥0} (hs : 0 < s) : W s = X s := ite_eq_right hs.ne'
  refine ⟨u,W,⟨data.x,?_,w0,full_horizon_transport D hu hb (stable_heat_restricts (some I))
    hc.pred hc same ⟨hx.1,hx.2.1,hx.2.2 T le_rfl⟩,?_,?_⟩,?_,?_⟩
  · intro s
    by_cases h : s = 0
    · subst s
      rw [w0]
      exact data.x
    rw [show W s = X s from ite_eq_right h]
    exact killed.1 s
  · intro s hs ht
    rw [w1 hs]
    have hf := (killed.2.2.2.2.1 s ht).1
    rw [empty_start] at hf
    exact full_formula_transport D MeasurableSet.univ hu
      (fun _ hφ => (openInterval I).test_meas Wiener s hφ)
      hc.pred hc.pred hx.1 (same_coefficient_prefix same ht) hf
  · intro s ht
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h|h
    · subst s
      rw [w0]
      exact data.support
    rw [w1 h]
    exact (killed.2.2.2.2.1 s ht).2
  · filter_upwards [ho T le_rfl,he.1] with ω h e
    filter_upwards [h.2,e] with p hp ep
    rw [← ep]
    exact hp
  intro s ht
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h|h
  · subst s
    rw [w0]
    exact data.start
  rw [w1 h]
  filter_upwards [ho s ht,hz s h ht] with ω e e'
  rw [← e']
  exact e.1

end Unified.DotTakeover.L44
