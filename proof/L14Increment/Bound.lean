import L14Increment.HeatEvent
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}


theorem start_mono (hm : μ.toMeasure ≤ ν.toMeasure) (hk : 0 < k) (f : Resolve.Probe)
    (r : ℝ) : start μ k f r ≤ start ν k f r := by
  have hi (η : FiniteMeasure ℝ) :
      Integrable (fun y => HeatStart.evolve η (1/(k:ℝ)) y * (f.flow r).f y) volume := by
    have hv := HeatStart.integrable η (t:=1/(k:ℝ)) (by positivity)
    exact hv.mul_bdd (f.flow r).f.continuous.aestronglyMeasurable
      (ae_of_all _ (f.flow r).f.norm_coe_le_norm)
  exact integral_mono (hi μ) (hi ν) (fun y => mul_le_mul_of_nonneg_right
    (HeatStart.mono μ hm (by positivity) y) ((f.flow r).pos y))

variable [F.IsComplete P]

theorem Pair.trial_bound {J : Band a k α} {D : MarkedPRM a P F}
    {hk : 0 < k} {hc : γ ∈ Icc (0:ℝ) 1} (e : Pair J D μ ν hk hc N p)
    (hm : μ.toMeasure ≤ ν.toMeasure) (f : Resolve.Probe) (hr : (t:ℝ) < r) (ht : t < N) :
    let b := SHEClosed.Conditional.Scheme.power (α:=α)
    let u := stage D J.layer μ b hk hc
    let x := stage ((J.turn N p).driver D) J.layer ν b hk hc
    ∀ᵐ ω ∂P, ‖trial J γ μ ν x u f r t ω‖ ≤ 1 := by
  intro b u x
  have l : ∀ᵐ ω ∂P, head μ k u f r t ω ≤ head ν k x f r t ω := by
    by_cases h : t = 0
    · exact ae_of_all _ fun ω => by simpa only [head,h,ite_true] using start_mono hm hk f r
    have ht0 := lt_of_le_of_ne bot_le (Ne.symm h)
    have hX := balance ((J.turn N p).driver D) J.layer ν b hk hc f ht0 hr
    have hU := balance D J.layer μ b hk hc f ht0 hr
    filter_upwards [e.2.1,hU,hX] with ω ho hu hx
    simp only [head,ite_eq_right h]
    exact integral_mono hu.1 hx.1 (fun y => mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (ho t ht0 ht.le y)) ((f.flow _).pos _))
  filter_upwards [l] with ω h
  rw [trial,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (sub_nonneg.mpr h)).trans
    (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => Band.psi_pos _))

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.start_mono
#print axioms SHEUnified.L14Increment.Pair.trial_bound
