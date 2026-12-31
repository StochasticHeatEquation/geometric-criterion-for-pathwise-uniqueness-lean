import L43.Mover

/-! Restart every scalar terminal test on the shifted PRM. The old branch
owns the mark at the cut. The new one begins strictly afterwards. -/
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


omit m in
theorem shift_read (l h : ℝ≥0) (φ : ℝ → ℝ) (U : Set ℝ)
    (c v : ℝ≥0 → Ω → ℝ → ℝ) :
    Shift.shifted (fun _ => l) (markPart (l+h) U (Ioi 0)
      (scalarRead (backward c (heatTest (l+h) φ)) (afterCut l v))) =
    markPart h U (Ioi 0) (scalarRead (backward (rel l c) (heatTest h φ)) (rel l v)) := by
  funext z
  rcases eq_or_lt_of_le (show 0 ≤ z.2.1 from bot_le) with e|ht
  · rw [Shift.shifted,markPart,markPart,
      indicator_of_notMem (show z.2 ∉ Ioc 0 h ×ˢ U ×ˢ Ioi (0:ℝ) from
        fun hh => hh.1.1.ne e) _]
    by_cases h0 : Shift.translate l z.2 ∈ Ioc 0 (l+h) ×ˢ U ×ˢ Ioi (0:ℝ)
    · rw [indicator_of_mem h0]
      simp [Shift.translate,scalarRead,backward,afterCut,← e]
    exact indicator_of_notMem h0 _
  have he : Shift.translate l z.2 ∈ Ioc 0 (l+h) ×ˢ U ×ˢ Ioi (0:ℝ) ↔
      z.2 ∈ Ioc 0 h ×ˢ U ×ˢ Ioi (0:ℝ) := by
    simp [Shift.translate,ht,show 0 < l+z.2.1 from add_pos_of_nonneg_of_pos bot_le ht]
  have hlt : l < l+z.2.1 := lt_add_of_pos_right _ ht
  rw [Shift.shifted,markPart,markPart]
  by_cases hh : z.2 ∈ Ioc 0 h ×ˢ U ×ˢ Ioi (0:ℝ)
  · rw [indicator_of_mem (he.mpr hh),indicator_of_mem hh]
    change z.2.2.2 * ((c (l+z.2.1) z.1 z.2.2.1 * afterCut l v (l+z.2.1) z.1 z.2.2.1) •
      heatTest (l+h) φ (l+z.2.1,z.2.2.1)) = _
    rw [afterCut,ite_eq_left hlt,heat_translate]
    rfl
  rw [indicator_of_notMem (mt he.mp hh),indicator_of_notMem hh]

def starts (T : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (φ : ℝ → ℝ) : Ω → ℝ :=
  startRead ξ (heatTest T φ)

theorem restart_formula
    (hx : FullFormulas D l U c v (Y l) (heatTest l) (starts l ξ))
    (hy : FullFormulas D (l+h) U c v (Y (l+h)) (heatTest (l+h)) (starts (l+h) ξ)) :
    FullFormulas (Shift.prm D l) h U (rel l c) (rel l v) (Y (l+h)) (heatTest h)
      (starts h (Y l)) := by
  have hs : l ≤ l+h := le_self_add
  have hs' := free_state_subtract D hs hx hy (K := 0) (by
    intro φ hm B hB
    filter_upwards with ω
    rw [Pi.add_apply,Pi.zero_apply,Pi.zero_apply,add_zero]
    unfold starts startRead massRead
    exact integral_congr_ae (ae_of_all _ fun y => (free_test_composition hs hm hB bot_le y).symm))
  intro φ hm B hB
  obtain ⟨J,hJ,e⟩ := hs' φ hm B hB
  have hz : ∀ᵐ ω ∂P, J l ω = 0 := by
    refine zero_before D hJ ?_
    intro z h
    simp only [markPart,indicator,scalarRead,backward,afterCut,ite_eq_right h.not_gt,
      mul_zero,zero_smul,ite_self]
  have ht := Shift.compensated_shift (τ := fun _ => l) (isStoppingTime_const F l)
    hJ (E := Shift.prm D l) (fun _ => rfl)
  rw [shift_read] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [hz,e] with ω h0 he
  simp only [h0,sub_zero,Pi.zero_apply,add_zero] at he ⊢
  rw [he]
  congr 1
  unfold starts startRead massRead
  apply integral_congr_ae
  filter_upwards with y
  simpa only [add_zero] using heat_translate l 0 h y φ

end Unified.Theory11.Restart43

#print axioms Unified.Theory11.Restart43.restart_formula
