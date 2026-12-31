import K3TwoTests
import K3GaussianMeas

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Zoom
open White Cut Unified.Theory10 CriticalGeometry Unified.Theory06.Vague
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}


theorem small_bad {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ρ τ : ℝ} (hp : 0 < ρ) {L : Ω → ℝ} (hn : 0 ≤ᵐ[Q] L)
    (hi : Integrable L Q) (he : (∫ w, L w ∂Q) < ρ*τ)
    {S : Set Ω} (h : ∀ᵐ w ∂Q, L w < ρ → w ∉ S) :
    Q.real S < τ := by
  have sub : S ≤ᵐ[Q] {w | ρ ≤ L w} := by
    filter_upwards [h] with w hw
    exact fun hS => le_of_not_gt (fun ht => hw ht hS)
  have le := ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae sub)
  apply lt_of_mul_lt_mul_left _ hp.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le hp.le)
    (lt_of_le_of_lt (mul_meas_ge_le_integral_of_nonneg hn hi ρ) he)
#print axioms small_bad
theorem stable_tests {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (k : ℝ) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d → ∀ hd : 0 < δ,
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (r : ℝ≥0),
      let V := shiftedD D r
      let B := remove a 0 δ hd f.continuous sf hf
      let Q := P[|absent V B]
      ∀ {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ)
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
    ∀ i, Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  obtain ⟨R,ρ,_,p,H⟩ := two_tests k M cp sp he
  filter_upwards [H,stable_terminal_pair hl hg' hf sf ha hc (-R) R (mul_pos p ht)] with d hd' hh
  intro δ hδ hd Ω m P _ F _ _ D r V B Q ι _ b g μ X u sol mg ag i
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  obtain ⟨U,hU⟩ := hh δ hδ hd P F D r b g μ X u sol mg ag
  obtain ⟨mu,rep,_,hi,low⟩ := hU i
  refine small_bad (Q:=completedLaw Q) p ?_ hi low ?_
  · exact ae_of_all _ fun _ => integral_nonneg (fun _ => abs_nonneg _)
  filter_upwards [rep,hq.ae_le (ag i)] with w hw gw
  intro err
  have mv : Measurable (fun y => U i w (1,y)) :=
    mu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨ig,ng,mass⟩ := ha _ gw.1
  obtain ⟨h₁,h₂⟩ := hd'.2 _ _ mv hw hg' f.continuous hf ig ng mass err
  exact fun h => h.elim (not_le.mpr h₁) (not_le.mpr h₂)
#print axioms stable_tests
theorem white_tests (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (k : ℝ) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      (Q : Measure Ω) [IsProbabilityMeasure Q] [(White.later F r).IsComplete Q]
      (Z : WhiteNoise Q (White.later F r))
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
    ∀ i, Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  obtain ⟨R,ρ,_,p,H⟩ := two_tests k M cp sp he
  filter_upwards [H,any_gaussian_meas hl hg' hf sf ha hc (-R) R (mul_pos p ht)] with d hd' hh
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g μ X u sol mg ag i
  obtain ⟨U,hU⟩ := hh δ hδ P F W r Q Z hq hp hv b g μ X u sol mg ag
  obtain ⟨mu,rep,_,hi,low⟩ := hU i
  refine small_bad (Q:=Q) p ?_ hi low ?_
  · exact ae_of_all _ fun _ => integral_nonneg (fun _ => abs_nonneg _)
  filter_upwards [rep,hq.ae_le (ag i)] with w hw gw
  intro err
  have mv : Measurable (fun y => U i w (1,y)) :=
    mu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨ig,ng,mass⟩ := ha _ gw.1
  obtain ⟨h₁,h₂⟩ := hd'.2 _ _ mv hw hg' f.continuous hf ig ng mass err
  exact fun h => h.elim (not_le.mpr h₁) (not_le.mpr h₂)
#print axioms white_tests
end SHEUnified.K3.Zoom