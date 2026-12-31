import L14Increment.Taylor
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


namespace Band

theorem stable_exponent_le (a : Stable.Index) (hk : 0 < k) {A : ℝ} (ha : 0 ≤ A) :
    (stable a hk).exponent A ≤ A^a.val := by
  have h := laplace_compensator a ha
  exact (setIntegral_le_integral (s:=Icc ((1:ℝ)/k) (k:ℝ)) h.1
    (ae_of_all _ fun z => psi_pos (A*z))).trans_eq h.2

theorem stable_exponent (a : Stable.Index) {v : ℕ → ℝ} {A : ℝ}
    (pv : ∀ n, 0 ≤ v n) (hv : Tendsto v atTop (𝓝 A)) :
    Tendsto (fun n => (stable a (k:=n+2) (by omega)).exponent (v n)) atTop (𝓝 (A^a.val)) := by
  have p : 0 ≤ A := ge_of_tendsto hv (Eventually.of_forall pv)
  let k (n : ℕ) : ℝ := ((n+2:ℕ):ℝ)
  let d (n : ℕ) := Icc (1/k n) (k n)
  let f (n : ℕ) := (d n).indicator (fun z => psi (v n * z))
  have tk : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have sm : Tendsto (fun n => 1/k n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tk
  have pos : ∀ᵐ z ∂marks a, 0 < z := by
    rw [ae_iff,show {z : ℝ | ¬ 0 < z} = Iic 0 by ext; simp,marks_nonpositive]
  have h : Tendsto (fun n => ∫ z, f n z ∂marks a) atTop
      (𝓝 (∫ z, psi (A*z) ∂marks a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => psi ((A+1)*z))
      ?_ ?_ (laplace_compensator a (show 0 ≤ A+1 by linarith)).1 ?_
    · exact Eventually.of_forall (fun n =>
        ((show Measurable (fun z => psi (v n * z)) by unfold psi; fun_prop).indicator
          measurableSet_Icc).aestronglyMeasurable)
    · filter_upwards [hv.eventually (gt_mem_nhds (show A < A+1 by linarith))] with n hn
      filter_upwards [pos] with z hz
      unfold f
      by_cases e : z ∈ d n
      · rw [indicator_of_mem e,Real.norm_of_nonneg (psi_pos _)]
        exact psi_mono (mem_Ici.mpr (mul_nonneg (pv _) hz.le))
          (mem_Ici.mpr (by positivity)) (mul_le_mul_of_nonneg_right hn.le hz.le)
      rw [indicator_of_notMem e,norm_zero]
      exact psi_pos _
    · filter_upwards [pos] with z hz
      have hc : Continuous psi := by unfold psi; fun_prop
      refine (hc.continuousAt.tendsto.comp (hv.mul_const z)).congr' ?_
      filter_upwards [sm.eventually (gt_mem_nhds hz),tk.eventually (eventually_ge_atTop z)]
        with n hn gn
      exact (indicator_of_mem (s:=d n) ⟨hn.le,gn⟩ (fun z => psi (v n*z))).symm
  have he : (∫ z, psi (A*z) ∂marks a) = A^a.val := (laplace_compensator a p).2
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact integral_indicator measurableSet_Icc

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.stable_exponent_le
#print axioms SHEUnified.L14Increment.Band.stable_exponent
