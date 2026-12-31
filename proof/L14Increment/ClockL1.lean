import L14Increment.Clock

/-! No envelope uniform in n is assumed. The convergence of the
spacetime energies is a hypothesis, not deduced from marginal laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Local17.Physical L14Amplitude
variable {E : Type*} [MeasurableSpace E] {m0 : Measure E}

theorem clock_L1 (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    {w v : ℕ → E → ℝ≥0} {X U : E → ℝ≥0} {c y : E → ℝ} {C : ℝ}
    (hw : Energy m0 w X) (hv : Energy m0 v U)
    (l : ∀ n z, v n z ≤ w n z)
    (mc : Measurable c) (hc : ∀ z, c z ∈ Icc 0 C) (pC : 0 ≤ C) (my : Measurable y) :
    Tendsto (fun n => ∫ z, |clock i γ n (c z) (y z) (w n z) (v n z) -
        (c z)^orderedAlpha i * ((X z:ℝ)^(orderedAlpha i*γ) - (U z:ℝ)^(orderedAlpha i*γ))| ∂m0)
      atTop (𝓝 0) := by
  obtain ⟨mw,mX,iw,iX,aw,tw⟩ := hw
  obtain ⟨mv,mU,_,iU,av,_⟩ := hv
  let a := orderedAlpha i
  let K := C^a
  have pK : 0 ≤ K := Real.rpow_nonneg pC _
  let B (n : ℕ) (z : E) := K * mass (w n z) + K * (mass (X z) + mass (U z))
  let g (z : E) := K * mass (X z) + K * (mass (X z) + mass (U z))
  have mr : Measurable (fun z => c z ^ a * ((X z:ℝ)^(a*γ) - (U z:ℝ)^(a*γ))) := by fun_prop
  have mR := (mass_meas mX).add (mass_meas mU)
  have iR : Integrable (fun z => K * (mass (X z) + mass (U z))) m0 := (iX.add iU).const_mul K
  refine varying_bound (B:=B) (g:=g)
    (fun n => continuous_abs.measurable.comp ((clock_meas i γ n mc my (mw n) (mv n)).sub mr))
    (fun n => (measurable_const.mul (mass_meas (mw n))).add (measurable_const.mul mR))
    ((measurable_const.mul (mass_meas mX)).add (measurable_const.mul mR))
    (fun n => ((iw n).const_mul K).add iR) ((iX.const_mul K).add iR)
    (fun z => by unfold g mass; positivity) ?_ ?_ ?_ ?_
  · intro n z
    have h := clock_bound i hg n (hc z) (y z) (l n z)
    refine ⟨abs_nonneg _,(abs_sub ..).trans ?_⟩
    rw [abs_of_nonneg h.1,abs_mul,abs_of_nonneg (Real.rpow_nonneg (hc z).1 _)]
    have hi := alpha_range i
    have lp := Real.rpow_le_rpow (hc z).1 (hc z).2 (zero_lt_one.trans hi.1).le
    refine add_le_add h.2 (mul_le_mul lp ((abs_sub ..).trans ?_) (abs_nonneg _) pK)
    rw [abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ (X z:ℝ) from (X z).val_nonneg) _),
      abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ (U z:ℝ) from (U z).val_nonneg) _)]
    exact add_le_add (power_major hi hg _) (power_major hi hg _)
  · filter_upwards [aw,av] with z p q
    have pg := (one_div_pos.mpr (zero_lt_one.trans (alpha_range i).1)).trans_le hg.1
    have h := clock_limit i pg p q (fun n => l n z) (hc z).1 (y z)
    simpa only [sub_self,abs_zero] using
      (h.sub (tendsto_const_nhds (x:=c z ^ orderedAlpha i *
        ((X z:ℝ)^(orderedAlpha i*γ) - (U z:ℝ)^(orderedAlpha i*γ))))).abs
  · filter_upwards [aw] with z p
    exact ((p.add (p.pow 2)).const_mul K).add tendsto_const_nhds
  · unfold B g
    simp only [integral_add ((iw _).const_mul K) iR,integral_add (iX.const_mul K) iR,
      integral_const_mul]
    exact (tw.const_mul K).add tendsto_const_nhds

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.clock_L1
