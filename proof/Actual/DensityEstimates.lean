import Actual.TV

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

theorem variation_meas (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hd : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)) :
    AEMeasurable (fun ω => variation μ (X T ω) T) P := by
  have hu : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hhm : Measurable (HeatStart.evolve μ T) := (show Continuous (HeatStart.evolve μ T) from
    continuous_iff_continuousAt.mpr fun x =>
      (HeatStart.joint_continuous μ ht x).comp (f:=fun y => ((T:ℝ),y))
        (continuous_const.prodMk continuous_id).continuousAt).measurable
  have hm : Measurable (Function.uncurry (fun x ω =>
      ‖(profile X ht x ω : ℝ) - HeatStart.evolve μ T x‖ₑ)) :=
    ((NNReal.continuous_coe.measurable.comp hu).sub (hhm.comp measurable_fst)).eNorm
  apply (hm.lintegral_prod_left' (μ:=volume)).aemeasurable.congr
  filter_upwards [hd,profile_aemass ha ht h] with ω hw hi
  have hmp := hu.comp (measurable_prodMk_right (α:=ℝ) (y:=ω))
  simp only [Function.comp_def,Function.uncurry] at hmp
  exact (variation_eq μ _ hmp hi hw (NNReal.coe_pos.mpr ht)).symm

variable [F.IsRightContinuous] [F.IsComplete P] {u : Paths.Field Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- The density-estimates conclusions in the Gaussian case. The same
nonnegative profile works for all q ≥ 1 and all spatial points. -/
theorem gaussian_density_estimates (h : Gaussian.WeakSolution W γ μ X u) :
    (∀ T : ℝ≥0, ∀ ht : 0 < T,
      Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) ∧
      (∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)) ∧
      AEMeasurable (fun ω => variation μ (X T ω) T) P ∧
      ∀ x, TerminalResult P X μ ht x (scaling 2 γ) γ (Ici 1) (whiteBound γ) ∧
        ∃ (hp : PredictableField F (probe u γ T x T))
          (hi : LocallySquareIntegrable P (probe u γ T x T)),
          ∀ᵐ ω ∂P, (profile X ht x ω : ℝ) = HeatStart.evolve μ T x +
            Real.sqrt 2 * localIntegral W hp hi T ω) ∧
    Tendsto (fun T : ℝ≥0 => ∫⁻ ω, variation μ (X T ω) T ∂P) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun T ht => ?_,gaussian_tv h⟩
  obtain ⟨hm,hr⟩ := gaussian_terminal h ht
  have hd := gaussian_density h ht
  exact ⟨hm,hd,variation_meas h.paths.adapted ht (fun x => (hr x).1) hd,hr⟩

/-- The density-estimates conclusions for 1 < α < 2, including the
endpoint q = 1. The scalar integral uses the original marked measure D. -/
theorem stable_density_estimates (h : Stable.LocalWeakSolution D γ μ X u) :
    (∀ T : ℝ≥0, ∀ ht : 0 < T,
      Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) ∧
      (∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)) ∧
      AEMeasurable (fun ω => variation μ (X T ω) T) P ∧
      ∀ x, TerminalResult P X μ ht x (scaling α.val γ) γ (Ico 1 α.val) (jumpBound α γ) ∧
        ∃ M, Stable.Compensated D (Stable.timeMarkField γ u (terminal T x)) M ∧
          ∀ᵐ ω ∂P, (profile X ht x ω : ℝ) = HeatStart.evolve μ T x + M T ω) ∧
    Tendsto (fun T : ℝ≥0 => ∫⁻ ω, variation μ (X T ω) T ∂P) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun T ht => ?_,stable_tv h⟩
  obtain ⟨hm,hr⟩ := stable_terminal h ht
  have hd := stable_density h ht
  exact ⟨hm,hd,variation_meas h.paths.adapted ht (fun x => (hr x).1) hd,hr⟩

end SHEClosed.Actual
