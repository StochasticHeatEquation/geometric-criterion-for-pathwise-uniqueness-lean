/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Moments.lean. -/
import Unified.Local17.PinJointFlow
import Unified.Local17.PinSHEClosedConditionalMomentBound
import Unified.Local17.PinSHEClosedConditionalMomentTransfer

open MeasureTheory Set Unified SheTheorem G17Closed.Conditional
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace G17Closed.Joint

def prefactor (μ : FiniteMeasure ℝ) :=
  μ.toMeasure.real univ * (Real.sqrt (2 * Real.pi))⁻¹

theorem heat_envelope (μ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HeatStart.evolve μ s y ≤ prefactor μ * s ^ (-(1/2 : ℝ)) := by
  refine (integral_mono (HeatStart.slice_integrable μ hs y)
    (integrable_const (heatKernel s 0)) (fun x => heatKernel_le_at_zero hs (y-x))).trans_eq ?_
  rw [integral_const, smul_eq_mul, heatKernel, ite_eq_left hs, Real.sqrt_mul (by positivity),
    Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  simp [prefactor, mul_assoc, mul_comm]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- Fixed-time terminal estimate. No joint measurability in time of U. -/
structure Slices (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (t k γ C q : ℝ) (U : ℝ → Ω → ℝ → ℝ≥0) : Prop where
  measurable : ∀ s ∈ Ioc 0 t, Measurable (fun p : Ω × ℝ => U s p.1 p.2)
  density : ∀ s ∈ Ioc 0 t, ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) =
    Paths.densityMeasure (U s ω)
  centered : ∀ s ∈ Ioc 0 t, ∀ y,
    eLpNorm (fun ω => (U s ω y : ℝ) - HeatStart.evolve μ s y) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C * (s ^ k + s ^ (k * (1 - γ)) * HeatStart.evolve μ s y ^ γ))

theorem predictable_root (path : Paths.PathData P F α μ X u)
    {t k C q : ℝ} (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hc : 0 ≤ C) (hq : 1 ≤ q)
    {U : ℝ → Ω → ℝ → ℝ≥0} (terminal : Slices P μ X t k γ C q U)
    {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (hj : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun r => X r p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1}) :
    ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (momentConstant t k γ C (prefactor μ) * (1 + p.1 ^ (-(1/2 : ℝ)))) := by
  have hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  apply predictable_moment_transfer P X u U t q
    (fun s _ => ENNReal.ofReal (momentConstant t k γ C (prefactor μ) * (1 + s ^ (-(1/2 : ℝ)))))
    f sep path.cadlag hj path.leftDensity hu terminal.measurable terminal.density
  · unfold Function.uncurry
    fun_prop
  · intro s hs
    filter_upwards with y
    exact terminal_bound P (fun ω => U s ω y)
      ((terminal.measurable s hs).comp measurable_prodMk_right)
      hs.1 hs.2 hk hg hg' hc (by unfold prefactor; positivity)
      (HeatStart.nonneg μ s y) (heat_envelope μ hs.1 y) hq (terminal.centered s hs y)

def scaling (α γ : ℝ) := (3 - α) / (2 * (α - α * γ))

theorem predictable_moments (path : Paths.PathData P F α μ X u)
    {t C q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hq : (α < 2 ∧ q = α * γ) ∨ (α = 2 ∧ 2 ≤ q))
    {U : ℝ → Ω → ℝ → ℝ≥0} (terminal : Slices P μ X t (scaling α γ) γ C q U)
    {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (hj : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun r => X r p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1}) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (α < 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ (α * γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(α * γ) / 2)))) ∧
      (α = 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(1/2 : ℝ))))) := by
  have ha0 : 0 < α := by linarith
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hk : 0 < scaling α γ := div_pos (by linarith) (by nlinarith)
  have hq1 : 1 ≤ q := by rcases hq with h|h <;> nlinarith [(div_le_iff₀ ha0).mp hg]
  have hroot := predictable_root path hk hg0.le hg'.le hc hq1 terminal f sep hj
  let D := momentConstant t (scaling α γ) γ C (prefactor μ)
  have hd : 0 ≤ D := by unfold D momentConstant prefactor; positivity
  rcases hq with ⟨hlt,rfl⟩ | ⟨he,_⟩
  · refine ⟨(2 * D) ^ (α * γ), by positivity, ?_⟩
    have hs : ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ), 0 < p.1 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using ae_of_all _ fun _ => hs.1
      · exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_fst (β := ℝ)))
    filter_upwards [hroot,hs] with p h hp
    exact ⟨fun _ => stable_power hp (by positivity) hd h, fun e => (hlt.ne e).elim⟩
  · exact ⟨D, hd, hroot.mono fun _ h => ⟨fun hlt => (hlt.ne he).elim, fun _ => h⟩⟩

end G17Closed.Joint
