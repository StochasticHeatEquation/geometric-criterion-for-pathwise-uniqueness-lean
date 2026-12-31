import L43.Relative

/-! On each scheduled piece the state used to restart is the actual
absolute-time state. No conditional law or independent noise is chosen. -/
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

open Unified.DotTakeover

omit m in
theorem no_source (ξ : Ω → FiniteMeasure ℝ) :
    startFlow ξ + sourceFlow 0 = startFlow ξ := by
  funext ω p
  simp [sourceFlow]

omit m in
theorem no_read (s : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) :
    densityStart s (heatTest s) ξ 0 = starts s ξ := by
  funext φ ω
  simp [densityStart,sourceRead,starts]

theorem whole_read (g : Whole D T U c v Y) (hs : s ≤ T) :
    FullFormulas D s U c v (Y s) (heatTest s) (starts s (Y 0)) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with e|e
  · subst s
    intro φ _ _ _
    refine ⟨0,?_,?_⟩
    · have hz : markPart 0 U (Ioi 0) (scalarRead (backward c (heatTest 0 φ)) v) = 0 := by
        funext z
        simp [markPart]
      rw [hz]
      exact Stable.Compensated.zero D
    filter_upwards with ω
    simp only [Pi.zero_apply,add_zero]
    exact (massRead_now 0 φ (Y 0 ω)).symm
  rw [← no_read]
  exact g.reads _ e hs

include hu hb hc in
theorem free_restarts (g : Whole D T U c v Y) (hle : l+h ≤ T) :
    Whole (Shift.prm D l) h U (L44.later l c) (L44.later l v) (L44.later l Y) := by
  have hl : l ≤ T := le_self_add.trans hle
  have hy := whole_read D g hl
  have hg := g.full
  rw [no_source] at hg
  have hv : Full D freeHeat (l+h) U c v (startFlow (Y 0)) :=
    ⟨hg.1,hg.2.1.mono fun _ hw => hw.mono_measure (box_mono hle _),
     fun s hs => hg.2.2 _ (hs.trans hle)⟩
  have hz : L44.later l Y 0 = Y l := by simp [L44.later]
  constructor
  · rw [hz,no_source]
    exact later_full D hu hb hc hv hy
  intro s _ hs
  rw [hz,no_read]
  exact restart_formula D hy (whole_read D g ((add_le_add_right hs l).trans hle))

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.free_restarts
