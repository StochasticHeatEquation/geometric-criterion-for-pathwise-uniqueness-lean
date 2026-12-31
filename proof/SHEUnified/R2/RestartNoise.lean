import SHEUnified.R2.RestartAtom
import SHEUnified.R2.RestartMask
import SHEUnified.R2.HorizonRestriction

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail Unified.Conv
open scoped Unified.Conv
set_option maxHeartbeats 800000

/-- Equality of the actual integrands on all marks. A jump at the cut
is included on the right, in the state from which one restarts. -/
theorem split_restart_marks
    {Ω : Type*} (U : Set ℝ) {s T : ℝ≥0} (hs : s ≤ T)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (x : Space) :
    markedSlice (fun ω t y => ⟪x - past s x,drive freeHeat T c u t ω y⟫)
        0 T (bandSet U (Ioi 0)) -
      markedSlice (fun ω t y => ⟪x,drive freeHeat T c (afterCut s u) t ω y⟫)
        0 T (bandSet U (Ioi 0)) =
      markPart s U (Ioi 0) (scalarRead (backward c (heatTest s (restartTest T s x))) u) := by
  funext z
  rw [Pi.sub_apply]
  unfold markedSlice markPart
  by_cases h : z.2 ∈ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
  · rw [indicator_of_mem h,indicator_of_mem h]
    have ht : 0 < z.2.1 := h.2.1
    by_cases hl : z.2.1 ≤ s
    · have hm : z.2 ∈ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) := ⟨⟨ht,hl⟩,h.1⟩
      rw [indicator_of_mem hm]
      simp only [drive,ite_eq_left ht,afterCut,ite_eq_right (not_lt.mpr hl),mul_zero,
        zero_smul,inner_zero_right,zero_mul,sub_zero,real_inner_smul_right,
        freeHeat,restart_test_value T s z.2.1 hl,scalarRead,backward,smul_eq_mul,
        max_eq_left (show 0 ≤ z.2.2.2 from le_of_lt h.1.2)]
      ring
    have hm : z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) := fun h' => hl h'.1.2
    rw [indicator_of_notMem hm]
    have hl' := lt_of_not_ge hl
    simp only [afterCut,ite_eq_left hl',drive,ite_eq_left ht,real_inner_smul_right,
      inner_sub_left,past_inner,freeHeat,future_start_projection T s z.2.1 hl'.le,
      inner_zero_right,mul_zero,sub_zero,sub_self]
  have hm : z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) :=
    fun h' => h ⟨h'.2,h'.1.1,h'.1.2.trans hs⟩
  rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem hm,sub_self]

theorem split_restart_noise
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {s T : ℝ≥0} (hs : s ≤ T)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    (hp : PredictableField F u) (hf : Square P T univ u)
    {X Y : ℝ≥0 → Ω → Space} (hx : Jump Conv.basis D (drive freeHeat T c u)
      0 T (bandSet U (Ioi 0)) X)
    (hy : Jump Conv.basis D (drive freeHeat T c (afterCut s u))
      0 T (bandSet U (Ioi 0)) Y)
    (x : Space) {J : ℝ≥0 → Ω → ℝ}
    (hj : Compensated D (markPart s U (Ioi 0)
      (scalarRead (backward c (heatTest s (restartTest T s x))) u)) J) :
    ∀ᵐ ω ∂P, ⟪x - past s x,X T ω⟫ - ⟪x,Y T ω⟫ = J s ω := by
  have hm : MeasurableSet (bandSet U (Ioi 0)) := measurable_snd (hu.prod measurableSet_Ioi)
  have hi := hx.scalarize (drive_pred freeHeat hc hp T) hm
    (jump_clock hu hb a (drive_supp freeHeat hc T u)
      (drive_mem hu freeHeat hc hp hf le_rfl)) (x - past s x)
  have hp' := after_cut_predictable s hp
  have hk := hy.scalarize (drive_pred freeHeat hc hp' T) hm
    (jump_clock hu hb a (drive_supp freeHeat hc T (afterCut s u))
      (drive_mem hu freeHeat hc hp' (after_cut_square s hf) le_rfl)) x
  have hd := hi.sub hk
  rw [split_restart_marks U hs c u x] at hd
  have ht := compensated_prefix_value hs hj (by
    intro z hz
    exact indicator_of_notMem
      (show z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) from fun h => hz.not_ge h.1.2) _)
  filter_upwards [hd.unique hj,ht] with ω hw hω
  exact (hw T).trans hω

end SHEUnified.R2
