import DotBias6.LogData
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

def dev (X U : ℝ≥0 → Ω → ℝ) (r u : ℝ≥0) (ω : Ω) :=
  invZ X r ω * diff X r u ω - diff U r u ω

theorem Data.gaps (h : Data F P X q U b V c a C) (M : Mesh s t) :
    let z := invZ X
    let H := fun r ω => z r ω ^ 2
    let J := fun r ω => (1+z r ω)^2
    Small P (sumGap M q b H (fun _ _ => 1)) ∧
    Small P (sumGap M q b H (fun r ω => 1+z r ω)) ∧
    Small P (sumGap M q c J z) := by
  intro z H J
  obtain ⟨D,hD,hb⟩ := h.bounds
  have hz : Adapted F z := h.adapted
  have hH : Adapted F H := fun r => (hz r).pow_const 2
  have hJ : Adapted F J := fun r => (measurable_const.add (hz r)).pow_const 2
  refine ⟨gap_limit M h.mx h.mu.meas hH (fun _ => measurable_const) hD ?_,
    gap_limit M h.mx h.mu.meas hH (fun r => measurable_const.add (hz r)) hD ?_,
    gap_limit M h.mx h.mv.meas hJ hz hD ?_⟩
  · filter_upwards [h.rel,h.cont,hb] with ω hr hc hw
    refine ⟨hr.1,hc.pow 2,fun r => ⟨(hw r).2.2.1,?_⟩⟩
    rw [abs_one]; exact (hw r).2.2.2.2.2
  · filter_upwards [h.rel,h.cont,hb] with ω hr hc hw using
      ⟨hr.1,hc.pow 2,fun r => ⟨(hw r).2.2.1,(hw r).2.1⟩⟩
  · filter_upwards [h.rel,h.cont,hb] with ω hr hc hw using
      ⟨hr.2,(continuous_const.add hc).pow 2,fun r => ⟨(hw r).2.2.2.1,(hw r).1⟩⟩

theorem Data.sq_sum (h : Data F P X q U b V c a C) (M : Mesh s t) :
    Tendsto (fun k => ∫ ω, M.total (fun r u => (dev X U r u ω)^2) k ∂P) atTop (𝓝 0) := by
  obtain ⟨D,hD,hb⟩ := h.bounds
  let z := invZ X
  have hz : Adapted F z := h.adapted
  have hx := small_err M h.mx (z:=fun r ω => z r ω ^ 2 + z r ω)
    (fun r => ((hz r).pow_const 2).add (hz r)) (hb.mono fun ω H r => (H r).2.2.2.2.1)
  have hu := small_err M h.mu (z:=fun r ω => 1 + z r ω)
    (fun r => measurable_const.add (hz r)) (hb.mono fun ω H r => (H r).2.1)
  have hv := small_err M h.mv hz (hb.mono fun ω H r => (H r).1)
  obtain ⟨_,h1,h2⟩ := h.gaps M
  refine (((((hx.add hu).sub hv).sub h1).add h2).integral).congr (fun k => integral_congr_ae ?_)
  filter_upwards [h.add] with ω hw
  unfold sumErr sumGap Mesh.total
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [gap,dev,err,diff,hw,z]
  ring

theorem Data.small_dev (h : Data F P X q U b V c a C) (M : Mesh s t) :
    Small P (fun k ω => M.total (fun r u => dev X U r u ω) k) := by
  obtain ⟨D,hD,hb⟩ := h.bounds
  have hw (r u) (he : r ≤ u) : Centered F P r u (dev X U r u) :=
    ((delta h.mx he).mul he (h.adapted r) (hb.mono fun ω H => (H r).1)).sub (delta h.mu he)
  have hh k := rows (n:=k+1) (M.mono k) (fun i => hw _ _ (M.mono k (Nat.le_succ i)))
  refine ⟨fun k => (hh k).1.integrable (by norm_num),
    abs_small (fun k => (hh k).1) ((h.sq_sum M).congr (fun k => (hh k).2.2.symm))⟩

#print axioms Data.small_dev
end DotBias6.LogGrid
