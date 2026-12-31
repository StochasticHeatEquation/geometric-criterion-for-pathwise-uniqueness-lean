import Unified.DotTakeover.G04Laplace.G04OriginalReadR3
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

theorem actual_stable_dual_laplace_product {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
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
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-aIdx.val*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,H,hTV⟩ := actual_stable_dual_laplace_comparison (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨K,hK,?_,hTV⟩
  intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
  have hA : MeasurableSet (aliveEvent σ T) := CompareBound.alive_measurableSet ho.stop
  have hV : Measurable (Lock.hold V σ T T) :=
    ((Lock.adapted ho.stop ho.raw.adapted ho.raw.paths T) T).mono (G.le _) le_rfl
  have hh := H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  dsimp only at hh
  rw [held_terminal_read (B:=B) (P:=P) (Q:=Q) (X r) V a hA,
    product_terminal_read (P:=P) (Q:=Q) (A:=aliveEvent σ T) (B:=B) (X r) (Lock.hold V σ T T)
      ((hx.paths.adapted r).mono (F.le _) le_rfl) hV (F.le r B hB) hA (NNReal.coe_pos.mpr ha)] at hh
  exact hh

theorem actual_gaussian_dual_laplace_product {N : WhiteNoise P F}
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
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-2*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,H,hTV⟩ := actual_gaussian_dual_laplace_comparison (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨K,hK,?_,hTV⟩
  intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
  have hA : MeasurableSet (aliveEvent σ T) := CompareBound.alive_measurableSet ho.stop
  have hV : Measurable (Lock.hold V σ T T) :=
    ((Lock.adapted ho.stop ho.raw.adapted ho.raw.paths T) T).mono (G.le _) le_rfl
  have hh := H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  dsimp only at hh
  rw [held_terminal_read (B:=B) (P:=P) (Q:=Q) (X r) V a hA,
    product_terminal_read (P:=P) (Q:=Q) (A:=aliveEvent σ T) (B:=B) (X r) (Lock.hold V σ T T)
      ((hx.paths.adapted r).mono (F.le _) le_rfl) hV (F.le r B hB) hA (NNReal.coe_pos.mpr ha)] at hh
  exact hh

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_stable_dual_laplace_product
#print axioms G04.Dual.Grid.actual_gaussian_dual_laplace_product
