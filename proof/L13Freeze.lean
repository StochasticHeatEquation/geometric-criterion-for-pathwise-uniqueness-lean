import L13Frozen

/- The deterministic defect in the actual heat equation is exactly
   the frozen integral minus the innovation of the target. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Refinement
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc)
open OrderChain.Stability (multiplier defect)
set_option maxHeartbeats 650000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   {R : Frame} {s t : ℝ≥0} {G : Ω → Fin R.width → ℝ → ℝ} {L : ℝ}
   {S : H →L[ℝ] H} {x : Ω → H}

lemma act_zero (r : ℝ → ℝ) : act r 0 = 0 := by
  classical
  unfold act
  split
  · rename_i h
    apply Lp.ext
    filter_upwards [h.coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy hz
    rw [hy,hz,Pi.zero_apply,mul_zero]
  rfl

variable [F.IsRightContinuous]

def freeze (h : Propagation.Bounds F R s L G) (hs : ∀ v, ‖S v‖ ≤ ‖v‖)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) : Frozen R P F s where
  b i ω := S (act (G ω i) (x ω))
  adapted i := by
    have ha := h.joint i
    have hb := h.bound
    have hl := h.nonneg
    let : MeasurableSpace Ω := F s
    exact S.continuous.measurable.comp (Spatial.measurable_act
      (G:=fun ω => G ω i) ha hl (fun ω => hb ω i) hx)
  mem i := by
    have ha : Measurable[F s] (fun ω => S (act (G ω i) (x ω))) := by
      have hb := h.joint i
      have hc := h.bound
      have hl := h.nonneg
      let : MeasurableSpace Ω := F s
      exact S.continuous.measurable.comp (Spatial.measurable_act
        (G:=fun ω => G ω i) hb hl (fun ω => hc ω i) hx)
    exact hm.of_le_mul (c:=L) ((ha.mono (F.le _) le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun ω => (hs _).trans (Stability.act_norm (h.spatial ω i)
        h.nonneg (h.bound ω i) _))

def innovation (S : H →L[ℝ] H) (a x y : Ω → H) (ω : Ω) := y ω - S (x ω) - a ω

variable [IsProbabilityMeasure P] [F.IsComplete P]
    (W : SheTheorem.WhiteNoise P F)

theorem identity (h : Propagation.Bounds F R s L G) (hs : ∀ v, ‖S v‖ ≤ ‖v‖)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) (a y : Ω → H) (t : ℝ≥0) (ω : Ω) :
    defect R W S G s t a x y ω =
      (∑ i, inc R W i s t ω • (freeze h hs hx hm).b i ω) - innovation S a x y ω := by
  have hu := Stability.expand R W s t ω (h.spatial ω) (h.bound ω) (x ω) 0
  simp only [act_zero,sub_zero] at hu
  unfold defect innovation
  rw [hu,map_add,map_sum]
  simp only [map_smul]
  change S (x ω) + (∑ i, inc R W i s t ω • S (act (G ω i) (x ω))) + a ω - y ω =
      (∑ i, inc R W i s t ω • S (act (G ω i) (x ω))) - (y ω - S (x ω) - a ω)
  abel

end OrderChain.Refinement
#check OrderChain.Refinement.identity
#print axioms OrderChain.Refinement.identity
