import L43.Mover

/-! Scalarize before translating. The predictable value at the cut is
canceled exactly by the shift identity. -/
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
theorem shift_slice (l h : ℝ≥0) (U : Set ℝ) (c v : ℝ≥0 → Ω → ℝ → ℝ) (x : Space) :
    Shift.shifted (fun _ => l)
      (markedSlice (fun ω t y => ⟪move (-(l:ℝ)) x,drive freeHeat (l+h) c (afterCut l v) t ω y⟫)
        0 (l+h) (bandSet U (Ioi 0))) =
    markedSlice (fun ω t y => ⟪x,drive freeHeat h (rel l c) (rel l v) t ω y⟫)
      0 h (bandSet U (Ioi 0)) := by
  funext z
  rcases eq_or_lt_of_le (show 0 ≤ z.2.1 from bot_le) with e|ht
  · rw [Shift.shifted,markedSlice,markedSlice,
      indicator_of_notMem (show z.2 ∉ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc 0 h from
        fun hh => hh.2.1.ne e) _]
    by_cases h0 : Shift.translate l z.2 ∈ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc 0 (l+h)
    · rw [indicator_of_mem h0]
      simp [Shift.translate,drive,afterCut,← e]
    exact indicator_of_notMem h0 _
  have he : Shift.translate l z.2 ∈ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc 0 (l+h) ↔
      z.2 ∈ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc 0 h := by
    simp [Shift.translate,bandSet,ht,show 0 < l+z.2.1 from add_pos_of_nonneg_of_pos bot_le ht]
  have hpos : 0 < l+z.2.1 := add_pos_of_nonneg_of_pos bot_le ht
  have hlt : l < l+z.2.1 := lt_add_of_pos_right _ ht
  rw [Shift.shifted,markedSlice,markedSlice]
  by_cases hh : z.2 ∈ bandSet U (Ioi 0) ∩ Prod.fst ⁻¹' Ioc 0 h
  · rw [indicator_of_mem (he.mpr hh),indicator_of_mem hh]
    change ⟪move (-(l:ℝ)) x,drive freeHeat (l+h) c (afterCut l v) (l+z.2.1) z.1 z.2.2.1⟫ *
        max z.2.2.2 0 =
      ⟪x,drive freeHeat h (rel l c) (rel l v) z.2.1 z.1 z.2.2.1⟫ * max z.2.2.2 0
    rw [drive,drive,ite_eq_left hpos,ite_eq_left ht,afterCut,ite_eq_left hlt,
      real_inner_smul_right,real_inner_smul_right,move_inner]
    simp only [freeHeat,move_atom,rel]
  rw [indicator_of_notMem (mt he.mp hh),indicator_of_notMem hh]

variable {X Z : ℝ≥0 → Ω → Space}

include hu hb hc in
theorem jump_translate (hp : PredictableField F v) (hf : Square P (l+h) univ v)
    (hs : Square P h univ (rel l v))
    (hx : Jump Conv.basis D (drive freeHeat (l+h) c (afterCut l v))
      0 (l+h) (bandSet U (Ioi 0)) X)
    (hz : Jump Conv.basis (Shift.prm D l) (drive freeHeat h (rel l c) (rel l v))
      0 h (bandSet U (Ioi 0)) Z) :
    ∀ᵐ ω ∂P, move l (X (l+h) ω) = Z h ω := by
  let F' := Shift.filtration (τ := fun _ => l) (isStoppingTime_const F l)
  have hp' : PredictableField F' (rel l v) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hp
  have hc' : Multiplier F' U (rel l c) L :=
    ⟨Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hc.pred,hc.nonneg,
      fun s => hc.bound (l+s),fun s => hc.supp (l+s)⟩
  have hm : MeasurableSet (bandSet U (Ioi 0)) := measurable_snd (hu.prod measurableSet_Ioi)
  have h (x : Space) : ∀ᵐ ω ∂P, ⟪x,move l (X (l+h) ω)⟫ = ⟪x,Z h ω⟫ := by
    have pp := after_cut_predictable l hp
    have hj := hx.scalarize (drive_pred freeHeat hc pp _) hm (jump_clock hu hb a
      (drive_supp freeHeat hc _ _) (drive_mem hu freeHeat hc pp (after_cut_square l hf) le_rfl))
      (move (-(l:ℝ)) x)
    have hk := hz.scalarize (drive_pred freeHeat hc' hp' _) hm (jump_clock hu hb a
      (drive_supp freeHeat hc' _ _) (drive_mem hu freeHeat hc' hp' hs le_rfl)) x
    have h0 : ∀ᵐ ω ∂P, ⟪move (-(l:ℝ)) x,X l ω⟫ = 0 := by
      refine zero_before D hj ?_
      intro z h
      simp [markedSlice,indicator,drive,afterCut,h.not_gt]
    have hi := Shift.compensated_shift (τ := fun _ => l) (isStoppingTime_const F l)
      hj (E := Shift.prm D l) (fun _ => rfl)
    rw [shift_slice] at hi
    filter_upwards [hi.unique hk,h0] with ω hw h0
    rw [← move_inner]
    simpa only [h0,sub_zero] using hw h
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i

end Unified.Theory11.Restart43

#print axioms Unified.Theory11.Restart43.jump_translate
