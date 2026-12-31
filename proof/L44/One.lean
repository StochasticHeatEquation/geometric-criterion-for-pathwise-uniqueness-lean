import L44.FromBudgets

/-! One restarted segment. The right solution is given independently,
while both the cap fields and all states on the left are constructed.
The time-zero state is fixed exactly, so cuts can be concatenated. -/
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


variable {X Y : ℝ≥0 → Law Ω}

def under (P : Measure Ω) (ξ ν : Law Ω) :=
  ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure

def onWindow (P : Measure Ω) (ξ : Law Ω) (I : ℝ × ℝ) :=
  ∀ᵐ ω ∂P, ∀ᵐ y ∂(ξ ω).toMeasure, y ∈ (openInterval I).V

omit [IsProbabilityMeasure P] in
theorem empty_data (T : ℝ≥0) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (ho : under P ξ ν) (hs : onWindow P ξ I) : PairData F P I T ξ ν 0 0 := by
  have d : Density F P T (0 : Emission Ω) :=
    ⟨measurable_const, fun _ _ _ => measurable_const,
      ae_of_all _ fun _ => integrable_zero _ _ _⟩
  exact ⟨hx,hy,ho,hs,d,d,ae_of_all _ fun _ => MemLp.zero,
    ae_of_all _ fun _ => MemLp.zero,ae_of_all _ fun _ =>
    ae_of_all _ fun _ => ⟨le_rfl,le_rfl,fun _ => rfl⟩⟩

structure Whole (T : ℝ≥0) (U : Set ℝ) (c v : ℝ≥0 → Ω → ℝ → ℝ)
    (Y : ℝ≥0 → Law Ω) : Prop where
  full : Full D freeHeat T U c v (startFlow (Y 0) + sourceFlow 0)
  reads : ∀ s, 0 < s → s ≤ T → FullFormulas D s U c v (Y s)
    (heatTest s) (densityStart s (heatTest s) (Y 0) 0)

structure SectionLaw (T : ℝ≥0) (I : ℝ × ℝ) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (X : ℝ≥0 → Law Ω) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  starts : X 0 = ξ
  full : Full D (stableHeat (some I)) T U c u
    ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener 0)
  reads : ∀ s, 0 < s → s ≤ T → FullFormulas D s U c u (X s)
    ((openInterval I).test Wiener s) (densityStart s ((openInterval I).test Wiener s) ξ 0)
  supported : ∀ s ≤ T, onWindow P (X s) I

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem segment (ht : 0 < T) (data : PairData F P I T ξ (Y 0) 0 0)
    (hfinite : FiniteOrder D I T U c ξ (Y 0) 0 0) (limits : Limits D I T U c ξ (Y 0) 0 0)
    (whole : Whole D T U c v Y) :
    ∃ u X, SectionLaw D T I U c u ξ X ∧ stripOrder P T u v ∧
      ∀ s ≤ T, under P (X s) (Y s) := by
  classical
  obtain ⟨K,H,_,_,_,h⟩ := compare_ordered_inputs D hu hb hc data hfinite limits
  let σ := capTime D hu hb
  let u := patch σ K
  have one (s : ℝ≥0) (hs : 0 < s) (e : s ≤ T) :
      ∃ x, Measurable[F s] x ∧ onWindow P x I ∧ Ordered P T x (Y s) u v ∧
        FullFormulas D s U c u x ((openInterval I).test Wiener s)
          (densityStart s ((openInterval I).test Wiener s) ξ 0) := by
    obtain ⟨A,B,hp,ho⟩ := h s e
    have eq := hp.2.2.2.2.2.2.2 v (Y s) whole.full (whole.reads s hs e)
    have ha := hp.2.2.2.1.2.2.1
    refine ⟨stateAt σ s A,ha.2.1,hp.2.2.1.2.mono fun _ hw => hw.2,?_,ha.2.2.2.2.2.1⟩
    filter_upwards [ho,eq] with ω hω ew
    refine ⟨by rw [← ew.1]; exact hω.1,?_⟩
    filter_upwards [hω.2,ew.2] with p hh ep
    rw [← ep]
    exact hh
  let X (s : ℝ≥0) := if h : 0 < s ∧ s ≤ T then (one s h.1 h.2).choose else ξ
  have X0 : X 0 = ξ := by simp [X]
  have good (s : ℝ≥0) (hs : 0 < s) (e : s ≤ T) :
      Measurable[F s] (X s) ∧ onWindow P (X s) I ∧ Ordered P T (X s) (Y s) u v ∧
        FullFormulas D s U c u (X s) ((openInterval I).test Wiener s)
          (densityStart s ((openInterval I).test Wiener s) ξ 0) := by
    rw [show X s = _ from dite_eq_left (show 0 < s ∧ s ≤ T from ⟨hs,e⟩)]
    exact (one s hs e).choose_spec
  obtain ⟨_,_,hp,_⟩ := h T le_rfl
  refine ⟨u,X,⟨data.x,?_,X0,hp.2.2.2.1.1,fun s h e => (good s h e).2.2.2,?_⟩,
    (good T ht le_rfl).2.2.1.mono fun _ e => e.2,?_⟩
  · intro s
    by_cases e : 0 < s ∧ s ≤ T
    · exact (good s e.1 e.2).1
    rw [show X s = ξ from dite_eq_right e]
    exact data.x.mono (F.mono bot_le) le_rfl
  · intro s e
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hz|hs
    · subst s
      rw [X0]
      exact data.support
    exact (good s hs e).2.1
  intro s e
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hz|hs
  · subst s
    rw [X0]
    exact data.start
  exact (good s hs e).2.2.1.mono fun _ h => h.1

end Unified.DotTakeover.L44
