import SHEUnified.R2.FreeTestComposition
import SHEUnified.R2.HorizonRestriction
import SHEUnified.R2.RestartMask
import Unified.Theory10.StateReadings

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable
set_option maxHeartbeats 600000

theorem free_test_mark_split
    {Ω : Type*} (U : Set ℝ) {s t : ℝ≥0} (hs : s ≤ t)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) :
    markPart t U (Ioi 0) (scalarRead (backward c (heatTest t φ)) u) -
      markPart s U (Ioi 0) (scalarRead
        (backward c (heatTest s (fun y => heatTest t φ (s,y)))) u) =
    markPart t U (Ioi 0) (scalarRead (backward c (heatTest t φ)) (afterCut s u)) := by
  funext z
  rw [Pi.sub_apply]
  unfold markPart
  by_cases h : z.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h]
    by_cases hl : z.2.1 ≤ s
    · have h' : z.2 ∈ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) := ⟨⟨h.1.1,hl⟩,h.2⟩
      rw [indicator_of_mem h']
      simp only [scalarRead,backward,free_test_composition hs hφ hB hl,
        afterCut,ite_eq_right (not_lt.mpr hl),mul_zero,zero_smul,sub_self]
    rw [indicator_of_notMem (show z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) from fun h' => hl h'.1.2)]
    simp only [sub_zero,scalarRead,afterCut,ite_eq_left (lt_of_not_ge hl)]
  have h' : z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) :=
    fun h' => h ⟨⟨h'.1.1,h'.1.2.trans hs⟩,h'.2⟩
  simp only [indicator_of_notMem h,indicator_of_notMem h',sub_zero]

/-- Split terminal readings on the original filtration. The cut measure
carries every mark and every input up to and including s. -/
theorem free_state_subtract
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ} {s t : ℝ≥0} (hs : s ≤ t)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Ω → FiniteMeasure ℝ}
    {G H K : (ℝ → ℝ) → Ω → ℝ}
    (hx : FullFormulas D s U c u X (heatTest s) G)
    (hy : FullFormulas D t U c u Y (heatTest t) H)
    (he : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      H φ =ᵐ[P] G (fun y => heatTest t φ (s,y)) + K φ) :
    FullFormulas D t U c (afterCut s u) Y (heatTest t)
      (fun φ ω => massRead (heatTest t φ) s (X ω) + K φ ω) := by
  intro φ hm B hb
  obtain ⟨hm',hb'⟩ := free_test_at_cut s t hm hb
  obtain ⟨J,hj,ej⟩ := hx _ hm' B hb'
  obtain ⟨L,hl,el⟩ := hy φ hm B hb
  have hn := hl.sub hj
  rw [free_test_mark_split U hs hm hb c u] at hn
  have ht := compensated_prefix_value hs hj (by
    intro z hz
    exact indicator_of_notMem
      (show z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) from fun h => hz.not_ge h.1.2) _)
  refine ⟨L-J,hn,?_⟩
  filter_upwards [ej,el,he φ hm B hb,ht] with ω hj' hl' h h'
  change massRead (heatTest t φ) s (X ω) = _ at hj'
  rw [hl',h,hj']
  simp only [Pi.sub_apply,Pi.add_apply,h']
  ring

end SHEUnified.R2

