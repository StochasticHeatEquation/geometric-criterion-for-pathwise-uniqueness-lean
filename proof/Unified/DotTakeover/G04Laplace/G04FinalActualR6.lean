import Unified.DotTakeover.G04Laplace.G04ActualPathDataR2
import Unified.DotTakeover.G04Laplace.G04UniformWindowR1
import Unified.DotTakeover.G04Laplace.G04RealEndpointR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace G04.Dual.Grid
open Smooth CompareBound

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {r t : ℝ≥0} {γ q : ℝ} {b : Branch}

theorem restart_window (ht : 0 < t) {a : ℝ≥0} (ha : 0 < a) (hat : a < t) :
    0 < t-a ∧ t-a < r+t ∧ r+t-(t-a) = r+a ∧ a ≤ r+t-(t-a) := by
  have hT : 0 < t-a := tsub_pos_of_lt hat
  have hTR : t-a < r+t := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_sub hat.le,NNReal.coe_add]
    linarith [NNReal.coe_pos.mpr ha,NNReal.coe_nonneg r]
  have hRT : r+t-(t-a) = r+a := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hTR.le,NNReal.coe_add,NNReal.coe_sub hat.le,NNReal.coe_add]
    ring
  exact ⟨hT,hTR,hRT,hRT.symm ▸ le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ r)⟩

theorem actual_stable_dual_laplace_comparison {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < aIdx.val) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw aIdx.val (b.drift ε) W)
        (he : EvolutionOn Q G μ W aIdx.val ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J aIdx.val γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T aIdx.val v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ ζ in aliveEvent σ T, ∫ ω in B,
            Real.exp (-(∫ x, HeatStart.evolve (X r ω) a x ∂(V T ζ).toMeasure)) ∂P ∂Q)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-aIdx.val*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < r+t := lt_of_lt_of_le ht (le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ r))
  obtain ⟨Km,hKm,hm⟩ := stable_uniform_window_moments (R:=r+t) hx hR
    ((branch_index_one_le b).trans hq.le) hqα
  have hg := gapConst_nonneg b hq
  refine ⟨b.gapConst q*Km,mul_nonneg hg hKm,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    obtain ⟨hT,hTR,hRT,haR⟩ := restart_window (r:=r) ht ha hat
    have hr : r ≤ r+t-T := by rw [hRT]; exact le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ a)
    have ham : (a:ℝ) ≤ ((r+t-T:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr haR
    have hmom := hm T a (NNReal.coe_pos.mpr ha) ham
    have hK : 0 ≤ Km*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q) := by positivity
    have hi : Integrable f := f.continuous.integrable_of_hasCompactSupport hc
    have hfix := fun (h : ℝ) (hh : 0 < h) (hh1 : h < 1) => actual_stable_fixed_compare (R:=r+t) (h:=h) hx D hw he ho hT hTR hr hB hh hh1 hq hqα
    have hTV := SHEClosed.Actual.stable_shifted_variation_finite hx r ha
    have H := actual_comparison_from_fixed (B:=B) (stable_actual_pathData hx) hf hi hs hμ ho hT hTR ha hRT
      (F.le r B hB) hq hqα hK hmom hTV hfix
    dsimp only at H
    rw [initial_expectation_real (P:=P) (B:=B) _ ((hx.paths.adapted (r+t)).mono (F.le _) le_rfl) f hf,
      stateExpectation_real (P:=P) (Q:=Q) (B:=B) (A:=aliveEvent σ T) (X r) (V T) ((hx.paths.adapted r).mono (F.le _) le_rfl)
        ((ho.raw.adapted T).mono (G.le _) le_rfl) (NNReal.coe_pos.mpr ha)] at H
    rw [← ho.raw.index]
    convert H using 1 <;> ring
  · have H := SHEClosed.Actual.stable_shifted_tv hx r
    simpa only [ENNReal.toReal_zero,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H

theorem actual_gaussian_dual_laplace_comparison {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw 2 (b.drift ε) W)
        (he : EvolutionOn Q G μ W 2 ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J 2 γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T 2 v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ ζ in aliveEvent σ T, ∫ ω in B,
            Real.exp (-(∫ x, HeatStart.evolve (X r ω) a x ∂(V T ζ).toMeasure)) ∂P ∂Q)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-2*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < r+t := lt_of_lt_of_le ht (le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ r))
  obtain ⟨Km,hKm,hm⟩ := gaussian_uniform_window_moments (R:=r+t) hx hR
    ((branch_index_one_le b).trans hq.le)
  have hg := gapConst_nonneg b hq
  refine ⟨b.gapConst q*Km,mul_nonneg hg hKm,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    obtain ⟨hT,hTR,hRT,haR⟩ := restart_window (r:=r) ht ha hat
    have hr : r ≤ r+t-T := by rw [hRT]; exact le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ a)
    have ham : (a:ℝ) ≤ ((r+t-T:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr haR
    have hmom := hm T a (NNReal.coe_pos.mpr ha) ham
    have hK : 0 ≤ Km*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q) := by positivity
    have hi : Integrable f := f.continuous.integrable_of_hasCompactSupport hc
    have hfix := fun (h : ℝ) (hh : 0 < h) (hh1 : h < 1) => actual_gaussian_fixed_compare (R:=r+t) (h:=h) hx D hw he ho hT hTR hr hB hh hh1 hq hqα
    have hTV := SHEClosed.Actual.gaussian_shifted_variation_finite hx r ha
    have H := actual_comparison_from_fixed (B:=B) (gaussian_actual_pathData hx) hf hi hs hμ ho hT hTR ha hRT
      (F.le r B hB) hq hqα hK hmom hTV hfix
    dsimp only at H
    rw [initial_expectation_real (P:=P) (B:=B) _ ((hx.paths.adapted (r+t)).mono (F.le _) le_rfl) f hf,
      stateExpectation_real (P:=P) (Q:=Q) (B:=B) (A:=aliveEvent σ T) (X r) (V T) ((hx.paths.adapted r).mono (F.le _) le_rfl)
        ((ho.raw.adapted T).mono (G.le _) le_rfl) (NNReal.coe_pos.mpr ha)] at H
    rw [← ho.raw.index]
    convert H using 1 <;> ring
  · have H := SHEClosed.Actual.gaussian_shifted_tv hx r
    simpa only [ENNReal.toReal_zero,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
end G04.Dual.Grid
#print axioms G04.Dual.Grid.restart_window
#print axioms G04.Dual.Grid.actual_stable_dual_laplace_comparison
#print axioms G04.Dual.Grid.actual_gaussian_dual_laplace_comparison
