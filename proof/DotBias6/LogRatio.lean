import DotBias6.LogDeviation
import DotBias6.LogSmall
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


variable [IsProbabilityMeasure P]

theorem Data.log_ratio (h : Data F P X q U b V c a C) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, log (1 + X t ω) = U t ω - b t ω / 2 := by
  let M : Mesh 0 t := mesh bot_le
  obtain ⟨D,hD,hb⟩ := h.bounds
  have hq := small_err M h.mx (z:=fun r ω => invZ X r ω ^ 2)
    (fun r => (h.adapted r).pow_const 2) (hb.mono fun ω H r => (H r).2.2.1)
  have hr : Small P (residual X q (logTest h.pos) M) := residual_limit M h.mx (logTest h.pos)
  have hs := (hr.add (h.small_dev M)).sub (hq.add (h.gaps M).1).half
  suffices hh : ∀ᵐ ω ∂P, log (1 + X t ω) - U t ω + b t ω / 2 = 0 by
    filter_upwards [hh] with ω hw using by linarith
  refine hs.unique ?_
  filter_upwards [h.low] with ω hw k
  let f r := log (1 + X r ω) - U r ω + b r ω / 2
  have hz : f 0 = 0 := by simp [f,h.mx.x0,h.mu.x0,h.mu.q0]
  change f t = _
  rw [← sub_zero (f t),← hz,← M.telescope f k]
  unfold Grid.residual totals sumErr sumGap Mesh.total
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [f,remainder,logTest,RealTest.drift,logF,logD,if_pos (hw _),max_eq_right (hw _),
    dev,invZ,err,diff,gap]
  ring

theorem Data.likelihood (h : Data F P X q U b V c a C) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 1 + X t ω = exp (U t ω - b t ω / 2) := by
  filter_upwards [h.low,h.log_ratio t] with ω hl he
  rw [← he,Real.exp_log (h.pos.trans_le (hl t))]
#print axioms Data.log_ratio
#print axioms Data.likelihood
end DotBias6.LogGrid
