import Unified.RenewWalshBase
import Unified.MildWhiteStops

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

omit m in
private theorem cell_window (D : SpatialCell) (s t : ℝ≥0) :
    zeroExtendField (timeWindow s t (stopField (fun _ : Ω => (t : WithTop ℝ≥0)) (cell D))) =
      (predictableBlock s t univ D).indicator (fun _ => (1:ℝ)) := by
  funext p
  by_cases hp : 0 ≤ p.1
  · have hl : s < p.1.toNNReal ↔ (s:ℝ) < p.1 := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp]
    have hr : p.1.toNNReal ≤ t ↔ p.1 ≤ t := Real.toNNReal_le_iff_le_coe
    simp only [zeroExtendField,ite_eq_left hp,timeWindow,mem_Ioc,stopField,WithTop.coe_le_coe,
      Real.toNNReal_pos,hl,hr,cell,predictableBlock,indicator,mem_prod,mem_univ,true_and]
    have hs : (0:ℝ) ≤ s := s.val_nonneg
    split_ifs <;> grind
  · have hn : ¬ (s:ℝ) < p.1 := fun h => hp (s.val_nonneg.trans h.le)
    simp [zeroExtendField,hp,predictableBlock,indicator,hn]

omit m in
private theorem cell_stopped (D : SpatialCell) (t : ℝ≥0) :
    zeroExtendField (stopField (fun _ : Ω => (t : WithTop ℝ≥0)) (cell D)) =
      (predictableBlock 0 t univ D).indicator (fun _ => (1:ℝ)) := by
  rw [← cell_window]
  funext p
  simp only [zeroExtendField,timeWindow,stopField,mem_Ioc,WithTop.coe_le_coe]
  split_ifs <;> rfl

theorem cell_mem (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (D : SpatialCell) (t : ℝ≥0) :
    MemLp (zeroExtendField (stopField (fun _ : Ω => (t : WithTop ℝ≥0)) (cell D)))
      2 (volume.prod (P.prod volume)) := by
  rw [cell_stopped]
  exact predictableBlock_memLp (F := F) bot_le (@MeasurableSet.univ Ω (F 0)) D

private theorem cell_block (W : WhiteNoise P F) (D : SpatialCell) (s t : ℝ≥0) (hst : s ≤ t) :
    let r := blockRep (P := P) (F := F) hst (@MeasurableSet.univ Ω (F s)) D
    ⇑(r.value W) =ᵐ[P] W.value (D.rectangle s t) := by
  intro r
  refine (r.grid.memLp_integral r.data W).coeFn_toLp.trans (Eventually.of_forall fun ω => ?_)
  simp [r,blockRep, ElementaryGrid.integral,ElementarySlab.integral,blockIntegral]
  change ∑ _ : Fin 1, ((Finset.univ : Finset (Fin 1)).card : ℝ) * W.value (D.rectangle s t) ω =
    W.value (D.rectangle s t) ω
  simp

variable [F.IsComplete P] [F.IsRightContinuous]

theorem cell_rect (W : WhiteNoise P F) (D : SpatialCell) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, W.value (D.rectangle s t) ω = localIntegral W (hD F D) (lD P D) t ω -
      localIntegral W (hD F D) (lD P D) s ω := by
  have ht := isStoppingTime_const F t
  have hp := (hD F D).stopField ht
  have hf := cell_mem P F D t
  let r := blockRep (P := P) (F := F) hst (@MeasurableSet.univ Ω (F s)) D
  have he : integralUpTo W hp hf t - integralUpTo W hp hf s = r.value W := by
    rw [integralUpTo_sub W hp hf hst]
    apply predictableIntegral_grid
    rw [cell_window]
    exact (blockRep_field (P := P) (F := F) hst (@MeasurableSet.univ Ω (F s)) D).symm.eventuallyEq
  have ha := Gaussian.localIntegral_agrees_stop W (hD F D) (lD P D) ht hf
  have hb := Lp.coeFn_sub (integralUpTo W hp hf t) (integralUpTo W hp hf s)
  rw [he] at hb
  filter_upwards [ha t,ha s,hb,cell_block W D s t hst] with ω htt hss hsub hval
  rw [htt le_rfl,hss (WithTop.coe_le_coe.mpr hst)]
  exact hval.symm.trans hsub

theorem box_rectangle (D : SpatialCell) (r s t : ℝ≥0) :
    box r (D.rectangle s t) = D.rectangle (r+s) (r+t) := by
  have he : (box r (D.rectangle s t)).carrier = (D.rectangle (r+s) (r+t)).carrier := by
    ext ⟨a,x⟩
    simp only [box,move,SpatialCell.rectangle,mem_image,mem_inter_iff,mem_prod,mem_Ioc,
      mem_ofPred_eq,NNReal.coe_add]
    constructor
    · rintro ⟨⟨u,y⟩,⟨⟨⟨hu,hu'⟩,hy⟩,_⟩,he⟩
      simp at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨⟨add_lt_add_right hu _,add_le_add_right hu' _⟩,hy⟩
    · rintro ⟨⟨ha,ha'⟩,hx⟩
      have hs : (0:ℝ) ≤ s := s.val_nonneg
      exact ⟨(a-r,x),⟨⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hx⟩,by dsimp; linarith⟩,
        by simp⟩
  generalize box r (D.rectangle s t) = A at *
  generalize D.rectangle (r+s) (r+t) = B at *
  cases A
  cases B
  congr

theorem rect_countable (W : WhiteNoise P F) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (hc : (range τ).Countable) :
    RectShift hτ W (stoppedWhite W hτ hc) := by
  intro D s t hst
  have h := (ae_ball_iff hc).mpr fun r _ =>
    cell_rect W D (r+s) (r+t) (add_le_add_right hst _)
  filter_upwards [h] with ω hω
  change W.value (box (τ ω) (D.rectangle s t)) ω = _
  rw [box_rectangle]
  exact hω (τ ω) (mem_range_self _)

end Unified.Shift
