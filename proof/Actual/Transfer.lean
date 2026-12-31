import Actual.FiniteRamp
import Actual.Scheme

open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ≥0 → Test → Ω → ℝ}

def flat (f : ℝ →ᵇ ℝ) : Test := fun z => f z.2

structure Tests (P : Measure Ω) (H : ℝ≥0 → Test → Ω → ℝ) : Prop where
  path : ∀ f : ℝ →ᵇ ℝ, ∀ᵐ ω ∂P, IsCadlag (fun t => H t (flat f) ω)
  zero : ∀ f : ℝ →ᵇ ℝ, ∀ᵐ ω ∂P, H 0 (flat f) ω = 0
  blocks : ∀ (f : ℝ →ᵇ ℝ) T, ScalarBlocks P (H T) f (fun ω t => H (min T t) (flat f) ω)

section
variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {γ : ℝ}

theorem white_tests {W : SheTheorem.WhiteNoise P F} (h : Gaussian.Multiplier W γ u) :
    Tests P h.noise :=
  ⟨fun f => ae_of_all _ fun ω => (h.noise_continuous (flat_good f) ω).isCadlag,
    fun f => ae_of_all _ fun ω => congrFun (h.noise_initial (flat_good f)) ω,white_blocks h⟩

theorem stable_tests {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (h : Inputs P F α.val γ u) (I : Test → ℝ≥0 → Ω → ℝ)
    (hi : ∀ g, Good g → Stable.Compensated D (Stable.timeMarkField γ u g) (I g) ∧
      Adapted F (I g) ∧ ∀ ω, IsCadlag fun t => I g t ω) :
    Tests P (fun t g => I g t) :=
  ⟨fun f => ae_of_all _ (hi _ (flat_good f)).2.2,fun f => initial_jump (hi _ (flat_good f)).1,
    jump_blocks h I (fun g hg => (hi g hg).1)⟩
end

theorem ramp_good (T : ℝ≥0) (f : ℝ →ᵇ ℝ) : Good (onTime T (ramp T f)) := by
  refine ⟨?_,(T:ℝ)*‖f‖,fun z => ?_⟩
  · have he : onTime T (ramp T f) = (Prod.fst ⁻¹' Ioc 0 T).indicator
        (fun z : ℝ≥0 × ℝ => ((T:ℝ)-z.1)*f z.2) := by
      ext z
      by_cases h : z.1 ∈ Ioc 0 T <;> simp [onTime,ramp,h]
    rw [he]
    exact ((measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)).mul
      (f.continuous.measurable.comp measurable_snd)).indicator (measurable_fst measurableSet_Ioc)
  · by_cases hz : z.1 ∈ Ioc 0 T
    · rw [onTime,indicator_of_mem hz,ramp,norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2))]
      exact mul_le_mul (sub_le_self _ z.1.val_nonneg) (f.norm_coe_le_norm _) (norm_nonneg _) T.val_nonneg
    · rw [onTime,indicator_of_notMem hz,norm_zero]
      positivity

theorem ramp_agrees (h : Tests P H) (f : ℝ →ᵇ ℝ) {q : ℚ} (hq : 0 < (q:ℝ))
    {T : ℝ≥0} (ht : (q:ℝ) ≤ T) :
    ramps (H T) f q =ᵐ[P] rampAt H f q := by
  have hb := horizon_ibp H (fun t => H t (flat f)) f (h.path f) (h.zero f) (h.blocks f)
  filter_upwards [hb.2 q hq,grid_integral (h.blocks f T)
    ((h.path f).mono fun ω hw => Tail.cadlag_min hw T)
    (by simpa using h.zero f) (Real.toNNReal q)] with ω h1 h2
  rw [intervalIntegral.integral_of_le hq.le] at h1
  rw [← h1,ramps,← h2.2,Real.coe_toNNReal _ hq.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h'
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr (h'.2.trans ht))]

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace (E × ℝ)]
    [OpensMeasurableSpace ((E × (ℕ → ℝ)) × ℝ)]

/-- Upstream joint convergence for bounded deterministic Borel multipliers
supported on integer windows. The recorded noise array is retained. -/
def ApproxLaw (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ∀ n, Ωn n → E) (Z : Ω → E)
    (Dn : ∀ n, Ωn n → ℕ → ℝ) (D : Ω → ℕ → ℝ)
    (Jn : ∀ n, Test → Ωn n → ℝ) (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ N : ℕ, 0 < N → ∀ g, Good g → (∀ z : ℝ≥0 × ℝ, z.1 ∉ Ioo 0 (N:ℝ≥0) → g z = 0) →
    TendstoInDistribution (fun n ω => ((X n ω,Dn n ω),Jn n g ω)) atTop
      (fun ω => ((Z ω,D ω),H N g ω)) Pn P

theorem ramp_laws {X : ∀ n, Ωn n → E} {Z : Ω → E} {Dn : ∀ n, Ωn n → ℕ → ℝ}
    {D : Ω → ℕ → ℝ} {Jn : ∀ n, Test → Ωn n → ℝ} (h : Tests P H)
    (law : ApproxLaw Pn P X Z Dn D Jn H) (f : ℝ →ᵇ ℝ) :
    RampLaws Pn P X Z (fun n => ramps (Jn n) f) (rampAt H f) := by
  intro q hq
  obtain ⟨N,hN⟩ := exists_nat_gt (q:ℝ)
  have hpos : 0 < N := by exact_mod_cast hq.trans hN
  have ht : (q:ℝ) ≤ (↑(N:ℝ≥0):ℝ) := by simpa using hN.le
  have hu : Real.toNNReal (q:ℝ) < (N:ℝ≥0) := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hq.le,NNReal.coe_natCast]
    exact hN
  have hs : ∀ z : ℝ≥0 × ℝ, z.1 ∉ Ioo 0 (N:ℝ≥0) →
      onTime (Real.toNNReal q) (ramp (Real.toNNReal q) f) z = 0 :=
    fun _ hz => indicator_of_notMem (s:=Ioc 0 (Real.toNNReal q)) (fun hq' => hz ⟨hq'.1,hq'.2.trans_lt hu⟩) _
  have hc : Continuous (fun p : (E × (ℕ → ℝ)) × ℝ => (p.1.1,p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hproj := (law N hpos _ (ramp_good _ f) hs).continuous_comp hc
  refine hproj.congr (fun _ => EventuallyEq.rfl) ?_
  filter_upwards [ramp_agrees h f hq ht] with ω hw
  exact Prod.ext rfl hw
end SHEClosed.Actual
