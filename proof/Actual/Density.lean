import Actual.JointLimit
import Actual.PairLimit

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace SHEClosed.Actual

theorem identify {ν : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {d : ℕ → ℝ}
    (hv : Tendsto ν atTop (𝓝 μ)) (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0))
    {w : ℝ → ℝ≥0} (hw : Measurable w) (hi : Integrable fun x => (w x : ℝ))
    (he : Tendsto (fun n => ∫ x, |HeatStart.evolve (ν n) (d n) x - (w x : ℝ)|) atTop (𝓝 0)) :
    (μ : Measure ℝ) = Paths.densityMeasure w := by
  have hf := hi.hasFiniteIntegral
  simp only [HasFiniteIntegral,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal] at hf
  let L : FiniteMeasure ℝ := ⟨Paths.densityMeasure w,isFiniteMeasure_withDensity hf.ne⟩
  obtain ⟨f,hf,hs⟩ := smooth_dense
  suffices μ = L by rw [this]; rfl
  apply hf.separates
  intro i
  have hp : Tendsto (fun n => (∫ x, HeatStart.evolve (ν n) (d n) x * f i x) -
      ∫ x, (w x : ℝ)*f i x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := he.mul_const ‖(f i).toBoundedContinuousFunction‖
    rw [zero_mul] at hu
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      HeatStart.test_error (f i).toBoundedContinuousFunction
        (HeatStart.integrable (ν n) (hd n)) hi) hu
  have hq := tendsto_nhds_unique ((pair_limit hv hd hl (f i) (hs i)).sub_const
    (∫ x, (w x : ℝ) * f i x)) hp
  change _ = ∫ x, f i x ∂Paths.densityMeasure w
  rw [Paths.densityMeasure,integral_withDensity_eq_integral_smul hw]
  exact sub_eq_zero.mp hq

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

omit m in
theorem identify_back {s : ℕ → ℝ≥0} {ω : Ω} {w : ℝ → ℝ≥0}
    (hs : ∀ n, s n < T) (hl : Tendsto s atTop (𝓝[<] T))
    (hw : Tendsto (fun t => X t ω) (𝓝[<] T) (𝓝 (X T ω)))
    (hmp : Measurable w) (hi : Integrable fun x => (w x : ℝ))
    (he : Tendsto (fun n => ∫ x, |back X T x (s n) ω - (w x : ℝ)|) atTop (𝓝 0)) :
    (X T ω : Measure ℝ) = Paths.densityMeasure w := by
  have hco : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (T:ℝ)) :=
    (NNReal.continuous_coe.tendsto T).comp (tendsto_nhdsWithin_iff.mp hl).1
  have hd : Tendsto (fun n => (T:ℝ) - s n) atTop (𝓝 0) := by
    simpa only [sub_self] using hco.const_sub (T:ℝ)
  have hν : Tendsto (fun n => X (s n) ω) atTop (𝓝 (X T ω)) := hw.comp hl
  unfold back at he
  exact identify hν (fun n => sub_pos.mpr (NNReal.coe_lt_coe.mpr (hs n))) hd hmp hi he

theorem identifies (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hb : ∀ s < T, ∀ x, (∫ ω, back X T x s ω ∂P) = HeatStart.evolve μ T x)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun s => X s ω) (𝓝[<] T) (𝓝 (X T ω))) :
    ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω) := by
  obtain ⟨s,hs,hl,he⟩ := profile_L1 ha ht h hb
  have hu : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  filter_upwards [hc,he,profile_aemass ha ht h] with ω hw hω hi
  have hmp := hu.comp (measurable_prodMk_right (α:=ℝ) (y:=ω))
  simp only [Function.comp_def,Function.uncurry] at hmp
  exact identify_back (X:=X) (ω:=ω) (w:=fun x => profile X ht x ω) hs hl hw hmp hi hω

variable [F.IsRightContinuous] [F.IsComplete P] {u : Paths.Field Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem gaussian_density (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) :
    ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω) :=
  identifies h.paths.adapted ht (fun x => ((gaussian_terminal h ht).2 x).1)
    (fun _ hs => gaussian_before h hs)
    ((h.paths.gaussian rfl).mono fun _ hw => hw.continuousWithinAt)

theorem stable_density (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) :
    ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω) :=
  identifies h.paths.adapted ht (fun x => ((stable_terminal h ht).2 x).1)
    (fun _ hs => stable_before h hs) (stable_left h ht)

end SHEClosed.Actual
