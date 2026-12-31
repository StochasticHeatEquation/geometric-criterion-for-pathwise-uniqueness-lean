import K3CommonGaussian
import K3Strip
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem any_gaussian (hl : 1/2 ≤ γ) (hg' : γ < 1)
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
      (g : Fin 2 → Ω → ℝ → ℝ) 
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i,
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q, IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) Q ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q) < ε := by
  filter_upwards [terminal_from_strip hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g μ X u sol mg ag
  have single (j : Fin 2) := H δ hδ P F W r Q Z hq hp hv b (fun _ => g j) (rate f δ)
    (μ j) (fun _ => X j) (fun _ => u j) (fun _ => sol j) (fun _ => mg j) (fun _ => ag j)
    (by
      intro s w y
      unfold rate
      split
      · exact div_nonneg (hf y) δ.coe_nonneg
      exact le_rfl)
  have donePair (j : Fin 2) := single j (by
    intro _ T hT
    have h := fixed_evolution (τ:=fun _ => r) (isStoppingTime_const F r) (rectangle W r) (sol j)
    obtain ⟨M₀,hM,hR⟩ := h.mild T
    have hu := h.paths.predictable
    obtain ⟨J,hJ,hpair⟩ := transfer (Unified.Shift.white W r) Z Conv.basis f.continuous sf hq hv
      (Conv.integrand_pred hu T γ) (h.conv_clock T) hM
    refine ⟨?_,_,J,hJ,?_⟩
    · filter_upwards [h.global_clock.filter_mono hq.ae_le] with w hw
      exact (hw T).ne
    filter_upwards [hR.filter_mono hq.ae_le,hpair,(ag j).filter_mono hq.ae_le] with w hw hJw hg
    obtain ⟨hi,heq⟩ := hJw T
    have hs := coord hu f δ T w γ hi
    have hw' := hw.2.2
    rw [Conv.spaceTime_eq] at hs hw'
    unfold AbsorbedAt
    rw [Conv.spaceTime_eq]
    rw [heq] at hw'
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),hw',hs,ae_restrict_of_ae (Lp.coeFn_add (J T w) _)] with p ht ep es ea
    have pt : 0 < p.1 := ht.1
    have gx := ha _ hg.1
    simp only [Pi.add_apply] at ea
    change _ = HeatStart.evolve (X j r w) p.1 p.2 + _ at ep
    rw [ea,es,start_heat _ gx.1 gx.2.1 hg.2] at ep
    exact ep.trans (by rw [sub_eq_add_neg,add_assoc,add_comm (J T w p),Unified.Theory12.HAP.heat,if_neg pt.ne'];rfl))
  choose U hU using donePair
  exact ⟨fun j => U j 0,fun j => hU j 0⟩
#print axioms any_gaussian
end SHEUnified.K3.White