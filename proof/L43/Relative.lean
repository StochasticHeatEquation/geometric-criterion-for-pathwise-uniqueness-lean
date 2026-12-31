import L43.ShiftJump
import L43.Projection
import L44.Splice
import L44.One

/-! The free solution and all state readings restart at any deterministic
cut on the actual translated clock, with its translated marked PRM. -/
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

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem later_square (hv : Square P (l+h) univ v) : Square P h univ (rel l v) := by
  filter_upwards [hv] with ω hw
  have hx := hw.mono_measure (Measure.restrict_le_self (s := {p : ℝ≥0 × ℝ | l < p.1}))
  rw [← translate_box] at hx
  exact hx.comp_of_map (shiftBox_embed l).measurable.aemeasurable

include hu hb hc in
theorem later_full
    (hx : Full D freeHeat (l+h) U c v (startFlow ξ))
    (hy : FullFormulas D l U c v (Y l) (heatTest l) (starts l ξ)) :
    Full (Shift.prm D l) freeHeat h U (rel l c) (rel l v) (startFlow (Y l)) := by
  have hp : PredictableField (restart F l) (rel l v) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hx.1
  have hf := later_square hx.2.1
  have hd := later_multiplier l hc
  have hm : MeasurableSet (bandSet U (Ioi 0)) := measurable_snd (hu.prod measurableSet_Ioi)
  have h0 := after_cut_predictable l hx.1
  refine ⟨hp,hf,?_⟩
  intro s hs
  have hh : l+s ≤ l+h := add_le_add_right hs _
  have hv : Square P (l+s) univ v := hx.2.1.mono fun _ he => he.mono_measure (box_mono hh _)
  have hv' := after_cut_square l hv
  have hf' := later_square hv
  obtain ⟨X,hX,he⟩ := hx.2.2 _ hh
  obtain ⟨W,hW⟩ := jump_exists Conv.basis D (drive_pred freeHeat hc h0 (l+s)) hm
    (jump_clock hu hb a (drive_supp freeHeat hc _ _) (drive_mem hu freeHeat hc h0 hv' le_rfl))
  obtain ⟨Z,hZ⟩ := jump_exists Conv.basis (Shift.prm D l) (drive_pred freeHeat hd hp s) hm
    (jump_clock hu hb a (drive_supp freeHeat hd _ _) (drive_mem hu freeHeat hd hp hf' le_rfl))
  refine ⟨Z,hZ,?_⟩
  have hm' := jump_translate D hu hb hc hx.1 hv hf' hW hZ
  have h1 := past_state D hu hb hc le_self_add hx.1 hv hX hW hy he
  filter_upwards [hm',h1] with ω hw hω
  rw [← hw]
  have h2 : ∀ᵐ p ∂Clock.spaceTime s, move l (W (l+s) ω) p = W (l+s) ω (tr l p) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (move_ae l _)
  filter_upwards [transfer l s hω,strip_eq l s,h2] with p ht hq h3
  have h4 := ht hq.1
  rw [slice,hq.2] at h4
  rw [h3]
  simpa only [slice,rel,startFlow,tr,Prod.fst_add,Prod.snd_add,zero_add,add_sub_cancel_left] using h4


end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.later_full
