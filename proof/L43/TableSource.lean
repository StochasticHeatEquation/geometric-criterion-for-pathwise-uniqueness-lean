import L43.SourceClock
import L40E.Entry

/-! Positive and zero relative prefixes for an arbitrary finite table.
The initial state on the shifted clock is the actual state at the cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure
open FiniteTable
variable {n : ℕ} (I : Inserts F n)

include hu hb hc in
theorem table_full (hx : Full D freeHeat (l+h) U c v (beforeInput I (startFlow ξ) impulseFlow))
    (hy : FullFormulas D l U c v (Y l) (heatTest l) (insertStart l (heatTest l) ξ I)) :
    Full (Shift.prm D l) freeHeat h U (rel l c) (rel l v)
      (beforeInput (FiniteTable.window l h I) (startFlow (Y l)) impulseFlow) := by
  apply sourced_full D hu hb hc hx hy
  intro s hs
  refine ⟨output freeHeat I ξ (l+s),insertOutput (l+s) (afterInserts l I),
    output freeHeat (FiniteTable.window l h I) (Y l) s,?_,?_,?_,?_⟩
  · filter_upwards with ω
    exact output_eq freeHeat I freeK free_meas free_atom ξ (l+s) ω
  · intro x
    filter_upwards with ω
    exact projected_output le_self_add ξ I ω x
  · filter_upwards with ω
    rw [free_output]
    exact moved l hs (Y l) I ω
  filter_upwards with ω
  exact output_eq freeHeat _ freeK free_meas free_atom (Y l) s ω

theorem table_read (hs : s ≤ h)
    (hx : FullFormulas D l U c v (Y l) (heatTest l) (insertStart l (heatTest l) ξ I))
    (hy : FullFormulas D (l+s) U c v (Y (l+s)) (heatTest (l+s))
      (insertStart (l+s) (heatTest (l+s)) ξ I)) :
    FullFormulas (Shift.prm D l) s U (rel l c) (rel l v) (Y (l+s)) (heatTest s)
      (insertStart s (heatTest s) (Y l) (FiniteTable.window l h I)) :=
  sourced_read D hx hy (closed_ae P l hs ξ I)

include hu hb in
theorem table_restart (hl : l+h ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (g : StableEvolution D none T c v ξ (.inserted .empty I) Y) :
    Full (Shift.prm D l) freeHeat h univ (rel l c) (rel l v)
      (givenField (T := h) none (Y l) (.inserted .empty (FiniteTable.window l h I))) ∧
    ∀ s ≤ h, FullFormulas (Shift.prm D l) s univ (rel l c) (rel l v) (Y (l+s)) (heatTest s)
      (givenStart (T := h) none (Y l) (.inserted .empty (FiniteTable.window l h I)) s) := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  have hf := on_support D hu hb hl pc hd he g.2.1
  rw [given_field] at hf
  have hp : PredictableField (restart F l) (rel l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  have hx (t : ℝ≥0) (ht : t ≤ T) :
      FullFormulas D t U d v (Y t) (heatTest t) (insertStart t (heatTest t) ξ I) :=
    read_support D hu ht pc hd he hf.1 (g.2.2.2.2.1 t ht).1
  have hy := hx l (le_self_add.trans hl)
  have hz := table_full D hu hb hd I hf hy
  have he' := later_coefficient hl he
  refine ⟨?_,?_⟩
  · rw [given_field]
    exact full_mark_transport (Shift.prm D l) hu hp (later_multiplier l hd).pred
      (same_coefficient_symm he') hz
  intro s hs
  exact read_original (Shift.prm D l) hu (Y := later l Y) hs hp (later_multiplier l hd)
    he' hz.1 (table_read D I hs hy (hx _ ((add_le_add_right hs l).trans hl)))

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.table_restart
