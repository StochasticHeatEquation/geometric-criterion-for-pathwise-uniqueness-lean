import K3Original
import K3Pair
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem terminal_pair (hl : 1/2 ≤ γ) (hg' : γ < 1)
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
      (u : Fin 2 → Paths.Field Ω) (η : Fin 2 → ℝ → Ω → ℝ → ℝ)
      (sol : ∀ i, Gaussian.Solution W γ μ (X i) (u i))
      (hu : ∀ i, Paths.PredictableField (later F r).predictable (after r (u i))),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂Q, (∫⁻ p, Clock.power (after r (u i)) (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂Q, clock 2 0 T (Conv.integrand T γ (after r (u i))) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred (hu i) T γ) hf M ∧
          (∀ᵐ w ∂Q, AbsorbedAt T γ (g i w) c (after r (u i)) w (M T w)))) →
      (∀ i, (∀ t > 0, Measurable (Function.uncurry (η i t)))) →
      (∀ i, (∀ t : ℝ, 0 < t → ∀ x, ∃ (hL : ∀ᵐ w ∂Q, clock 2 0 t.toNNReal (pole t.toNNReal x γ (after r (u i))) w ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
          Walsh Z b (pole_pred (hu i) t.toNNReal x γ) hL L ∧
          (fun w => η i t w x) =ᵐ[Q] L t.toNNReal)) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i,
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q, IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) Q ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q) < ε := by

  filter_upwards [self_mem_nhdsWithin,Pair.terminal_white hl hg' hf sf ha hc x₀ x₁ he]
    with d hd H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g c μ X u η sol hu mg ag cn hs me hn
  subst d
  have pos : 0 < δ := NNReal.coe_pos.mp hd
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact ⟨(ha _ hw.1).1,(ha _ hw.1).2.1,hw.2⟩
  choose U hm rep iu eqn using fun i => tilted_reader (sol i) r δ pos b sf hq hp Z hv
    (hg i) (η i) (fun t ht x => by
      obtain ⟨l,L,j,hL⟩ := hn i t ht x
      exact ⟨_,l,L,j,hL⟩)
  let Y : Fin 2 → Ω → Source := fun i ω p => U i ω p
  have my (i) : Measurable (Function.uncurry (Y i)) :=
    NNReal.continuous_coe.measurable.comp (hm i)
  have raw (i) : ∀ᵐ ω ∂Q,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ Y i ω (t,x)) ∧
      Integrable (sink γ f (Y i ω)) slab := by
    filter_upwards [iu i] with ω hi
    exact ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => NNReal.coe_nonneg _,
      source_integrable ⟨by linarith,hg'⟩ sf ((my i).comp (measurable_const.prodMk measurable_id))
        (fun _ => NNReal.coe_nonneg _) hi⟩
  have mg' (i) : Measurable[((later F r) 0).prod (borel ℝ)] (Function.uncurry (g i)) := by
    rw [later,Unified.Shift.const,add_zero]
    exact mg i
  have app := H Q (later F r) Z b g c (fun i => after r (u i)) η Y hu mg'
    (fun i => hq.ae_le ((ag i).mono fun _ h => h.1)) cn hs me hn my raw eqn
  refine ⟨U,fun i => ⟨?_,app i⟩⟩
  have er := rep i 1 ⟨zero_lt_one,le_rfl⟩
  rw [mul_one,← NNReal.coe_add,Real.toNNReal_coe] at er
  exact er

#print axioms terminal_pair
end SHEUnified.K3.White