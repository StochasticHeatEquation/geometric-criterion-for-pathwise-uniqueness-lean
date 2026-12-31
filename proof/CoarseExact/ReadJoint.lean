import CoarseExact.JointValue

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
set_option maxHeartbeats 1200000

theorem joint_payoff_read {ι : Type*} [MeasurableSpace ι] {s : ι → ℝ}
    {U : ι → State} (hs : Measurable s) (hU : Measurable U) (K e R : ℝ) :
    Measurable (fun i => payoff (V K e R (s i)) (U i)) := by
  have hf : Measurable (fun z : ι × ℝ => V K e R (s z.1) z.2) := by
    have h1 : Measurable (fun z : ι × ℝ => s z.1) := hs.comp measurable_fst
    have h2 : Measurable (fun z : ι × ℝ => z.2) := measurable_snd
    unfold V square
    fun_prop
  have hm : Measurable (fun i : ι => ∫ y, V K e R (s i) y ∂(U i : Measure ℝ)) :=
    joint_finite_integral (f:=fun z : ι × ℝ => V K e R (s z.1) z.2) (U:=U) hU hf
  change Measurable (fun i => Real.exp (-(∫ y, V K e R (s i) y ∂(U i : Measure ℝ))))
  exact hm.neg.exp

theorem past_read_joint_simple {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℝ≥0 → Ω → State} (hY : Measurable (Function.uncurry Y))
    {q : ℝ × Ω → ℝ≥0} (hq : Measurable q) (b K e R : ℝ) :
    Measurable (fun z : ℝ × Ω => payoff (V K e R (b-q z)) (Y (q z) z.2)) := by
  have hq' : Measurable (fun z : ℝ × Ω => b - (q z : ℝ)) :=
    measurable_const.sub (NNReal.continuous_coe.measurable.comp hq)
  have hy' : Measurable (fun z : ℝ × Ω => Y (q z) z.2) :=
    hY.comp (hq.prodMk measurable_snd)
  exact joint_payoff_read hq' hy' K e R

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.joint_payoff_read
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.past_read_joint_simple
