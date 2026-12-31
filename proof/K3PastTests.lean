import K3PastTerminal
import K3BothTests
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Zoom
open White Cut Unified.Theory10 CriticalGeometry Unified.Theory06.Vague
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}


theorem complete_event {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} (he : MeasurableSet E) (B : Set Ω) :
    (Q[|E]).real B = ((completedLaw Q)[|E]).real B := by
  have h : @MeasurableSet (NullMeasurableSpace Ω Q) _ E := he.nullMeasurableSet
  have q := cond_apply (μ:=Q) he B
  have p := cond_apply (μ:=completedLaw Q) h B
  exact congrArg ENNReal.toReal (q.trans p.symm)

theorem stable_tests_past {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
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
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∀ i, (Q[|B₀]).real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  obtain ⟨R,ρ,_,p,H⟩ := two_tests k M cp sp he
  filter_upwards [H,stable_terminal_past hl hg' hf sf ha hc (-R) R (mul_pos p ht)] with d hd' hh
  intro δ hδ hd Ω m P _ F _ _ D r V B Q ι _ b g μ X u sol mg ag B₀ mb pb mem i
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  obtain ⟨U,hU⟩ := hh δ hδ hd P F D r b g μ X u sol mg ag B₀ mb pb mem
  obtain ⟨mu,rep,_,hi,low⟩ := hU i
  have mB : @MeasurableSet (NullMeasurableSpace Ω Q) _ B₀ := (show MeasurableSet B₀ from F.le _ _ mb).nullMeasurableSet
  letI : IsProbabilityMeasure ((completedLaw Q)[|B₀]) := cond_isProbabilityMeasure pb
  have pq : (completedLaw Q)[|B₀] ≪ (completedLaw Q) := cond_absolutelyContinuous
  rw [complete_event (F.le _ _ mb)]
  refine small_bad (Q:=(completedLaw Q)[|B₀]) p ?_ hi low ?_
  · exact ae_of_all _ fun _ => integral_nonneg (fun _ => abs_nonneg _)
  filter_upwards [pq.ae_le rep,pq.ae_le (hq.ae_le (mem i)),ae_cond_mem (μ:=(completedLaw Q)) mB] with w hw gw hew
  intro err
  have mv : Measurable (fun y => U i w (1,y)) :=
    mu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨ig,ng,mass⟩ := ha _ (gw hew)
  obtain ⟨h₁,h₂⟩ := hd'.2 _ _ mv hw hg' f.continuous hf ig ng mass err
  exact fun h => h.elim (not_le.mpr h₁) (not_le.mpr h₂)
#print axioms stable_tests_past
theorem white_tests_past (hl : 1/2 ≤ γ) (hg' : γ < 1)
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
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∀ i, (Q[|B₀]).real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  obtain ⟨R,ρ,_,p,H⟩ := two_tests k M cp sp he
  filter_upwards [H,any_gaussian_past hl hg' hf sf ha hc (-R) R (mul_pos p ht)] with d hd' hh
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g μ X u sol mg ag B₀ mb pb mem i
  obtain ⟨U,hU⟩ := hh δ hδ P F W r Q Z hq hp hv b g μ X u sol mg ag B₀ mb pb mem
  obtain ⟨mu,rep,_,hi,low⟩ := hU i
  have mB : @MeasurableSet Ω _ B₀ := F.le _ _ mb
  letI : IsProbabilityMeasure (Q[|B₀]) := cond_isProbabilityMeasure pb
  have pq : Q[|B₀] ≪ Q := cond_absolutelyContinuous
  refine small_bad (Q:=Q[|B₀]) p ?_ hi low ?_
  · exact ae_of_all _ fun _ => integral_nonneg (fun _ => abs_nonneg _)
  filter_upwards [pq.ae_le rep,pq.ae_le (hq.ae_le (mem i)),ae_cond_mem (μ:=Q) mB] with w hw gw hew
  intro err
  have mv : Measurable (fun y => U i w (1,y)) :=
    mu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨ig,ng,mass⟩ := ha _ (gw hew)
  obtain ⟨h₁,h₂⟩ := hd'.2 _ _ mv hw hg' f.continuous hf ig ng mass err
  exact fun h => h.elim (not_le.mpr h₁) (not_le.mpr h₂)
#print axioms white_tests_past
end SHEUnified.K3.Zoom