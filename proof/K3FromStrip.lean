import K3AllNoise
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem terminal_from_strip (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      (Q : Measure Ω) [IsProbabilityMeasure Q] [(later F r).IsComplete Q]
      (Z : WhiteNoise Q (later F r))
      (_ : Q ≪ P) (_ : P ≪ Q)
      (_ : Z.value = Theory05.Walsh.Noise.value (Unified.Shift.white W r) (control f δ))
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (μ : FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ μ (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂Q, (∫⁻ p, Clock.power (after r (u i)) (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂Q, clock 2 0 T (Conv.integrand T γ (after r (u i))) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred (Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) (sol i).paths.predictable) T γ) hf M ∧
          (∀ᵐ w ∂Q, AbsorbedAt T γ (g i w) c (after r (u i)) w (M T w)))) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i,
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q, IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) Q ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q) < ε := by

  filter_upwards [terminal_pair hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g c μ X u sol mg ag cn hs
  have hu (i) : Paths.PredictableField (later F r).predictable (after r (u i)) :=
    Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) (sol i).paths.predictable
  have mg' (i) : Measurable (Function.uncurry (g i)) :=
    (mg i).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact ⟨(ha _ hw.1).1,(ha _ hw.1).2.1,hw.2⟩
  choose η me hn using fun i => all_noise (sol i) r δ b sf hq Z hv (mg' i) (hg i) (hu i)
  exact H δ hδ P F W r Q Z hq hp hv b g c μ X u η sol hu mg ag cn hs me hn

#print axioms terminal_from_strip
end SHEUnified.K3.White