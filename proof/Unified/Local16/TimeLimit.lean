import Unified.Local16.TimeCut

/-! Bounded cutoff limit along the original time partitions.
The proof follows Foundation MildKernelLimit with a general limiting rate. -/
open MeasureTheory Set Filter Topology Unified.Mild Unified.Gaussian Unified.Clock
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.WeakTime

variable {T : ℝ≥0} {φ ψ : Family} {A : ℝ}

theorem eventually_spaceDeriv (φ : Family) (s x : ℝ) :
    ∀ᶠ R : ℕ in atTop, spaceDeriv (trim R φ) s x = deriv (deriv (φ s)) x := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop n] with R hR
  have hg : trim R φ s =ᶠ[𝓝 x] φ s := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    exact (congrArg (· * φ s w) (test_core (hw.le.trans (Nat.cast_le.mpr hR)))).trans
      (one_mul _)
  exact hg.deriv.deriv.eq_of_nhds


private theorem test_eventually (x : ℝ) : ∀ᶠ R : ℕ in atTop, test R x = 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact (eventually_ge_atTop n).mono fun _ hR => test_core (hn.le.trans (Nat.cast_le.mpr hR))

theorem Smooth.pair_limit (h : Smooth T φ ψ A) (μ : FiniteMeasure ℝ)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) :
    Tendsto (fun R => pair μ (trim R φ s)) atTop (𝓝 (pair μ (φ s))) := by
  obtain ⟨C,hC⟩ := h.regular
  unfold pair
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun R => ((hC R).test s hs).1.continuous.aestronglyMeasurable)
    (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).1) ?_
  filter_upwards with x
  exact tendsto_const_nhds.congr' ((test_eventually x).mono fun R hR => by simp [trim,hR])

theorem Smooth.good (h : Smooth T φ ψ A) : Good (onTime T (φ)) := by
  have hC := h.pos
  refine ⟨?_, A, fun z => ?_⟩
  · have he : onTime T (φ) = (Prod.fst ⁻¹' Ioc 0 T).indicator
        (fun z : ℝ≥0 × ℝ => φ z.1 z.2) := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T <;> simp [onTime,hz]
    rw [he]
    exact (h.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)).indicator
      (measurable_fst measurableSet_Ioc)
  · unfold onTime
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      exact (h.bound _ (time_mem hz.2) _).1
    · simpa [hz] using hC

theorem onTime_limit (T : ℝ≥0) (φ : Family) (z : ℝ≥0 × ℝ) :
    Tendsto (fun R => onTime T (trim R φ) z) atTop (𝓝 (onTime T (φ) z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [test_eventually z.2] with R hR
  simp [onTime,trim,hR]

theorem Smooth.operator_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {J : Test → Ω → ℝ}
    (h : Smooth T φ ψ A) (hJ : Operator P X T J) :
    TendstoInMeasure P (fun R => J (onTime T (trim R φ))) atTop (J (onTime T (φ))) := by
  obtain ⟨C,hC⟩ := h.regular
  refine hJ.limit (B := C) (fun R => ?_) (fun R z => ?_) h.good
    (onTime_limit T φ)
  · have he : onTime T (trim R φ) = fun z => test R z.2 * onTime T (φ) z := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T <;> simp [onTime,trim,hz]
    rw [he]
    exact ((test_smooth R).1.continuous.measurable.comp measurable_snd).mul h.good.1
  · unfold onTime
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [indicator_of_mem hz]
      exact ((hC R).bound _ (time_mem hz.2) _).1
    · simpa [hz] using (hC R).pos


theorem Smooth.rate_limit (h : Smooth T φ ψ A) (Y : Trajectory)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) :
    Tendsto (fun R => rate Y (trim R φ) (trim R ψ) s) atTop (𝓝 (rate Y φ ψ s)) := by
  obtain ⟨C,hC⟩ := h.regular
  let μ := Y s.toNNReal
  have hs₁ : Tendsto (fun R => pair μ (spaceDeriv (trim R φ) s)) atTop (𝓝 (pair μ (spaceDeriv φ s))) := by
    unfold pair
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun R => (section_cont (hC R).lap hs).aestronglyMeasurable)
      (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).2.2) ?_
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((eventually_spaceDeriv φ s x).mono fun _ hx => hx.symm)
  have hs₂ : Tendsto (fun R => pair μ (trim R ψ s)) atTop (𝓝 (pair μ (ψ s))) := by
    unfold pair
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun R => (section_cont (hC R).dt hs).aestronglyMeasurable)
      (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).2.1) ?_
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((test_eventually x).mono fun R hR => by simp [trim,hR])
  exact (hs₁.const_mul (1/2:ℝ)).add hs₂

end Unified.Local16.WeakTime
