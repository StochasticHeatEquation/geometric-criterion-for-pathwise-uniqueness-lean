import K3PastMass

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}
open Unified.Theory06.Vague Physical
variable {γ k : ℝ}

theorem fixed_jump {a : Index} (D : MarkedPRM a P F) (hl : 1/a.val ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f)) (hk : 0 ≤ k)
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    (∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ δ : ℝ≥0, (δ:ℝ) = d → ∀ hd : 0 < δ,
      let Q := nLaw D sf hf r δ hd
      ∀ i, Q.real {w |
        ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
        ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
          ∫ x, ψ x * transform γ f (g i w) x|} < τ) ∧
    (∀ τ : ℝ, 0 < τ → ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
      let Q := nLaw D sf hf r δ hd
      ∀ i, Q.real {w | R < zoomY δ k (X i (r+δ) w)} < τ) := by
  have cuts {τ : ℝ} (hτ : 0 < τ) := cut_both (P:=P) g mg (fun i => (ag i).mono fun _ h => ⟨h.1,h.2.1⟩) hτ
  constructor
  · intro ψ cp sp ε τ he ht
    obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
    filter_upwards [commonN_tests_past hl hg hf sf ha hc k cp sp he (half_pos ht)] with d H
    intro δ hδ hd Q i
    obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
    letI : IsProbabilityMeasure Q := pr
    exact discard_cond (Q:=Q) (F.le r _ me) (eq.trans_ne pe)
      ((same_compl (F.le r _ me) eq).trans_lt small)
      (H δ hδ hd P F D r g μ X u sol mg ag E me pe mem i)
  intro τ ht
  obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
  obtain ⟨R,rp,H⟩ := stable_tail_actual hk hm (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Q i
  obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
  letI : IsProbabilityMeasure Q := pr
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ M := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le (ha _ (hwm hwE)).2.2
  have bound := H Ω P F D r δ hd ⟨NNReal.coe_pos.mpr hd,hδ⟩ sf hf (sol i) E me start
  exact discard_tail (Q:=Q) ht ((same_compl (F.le r _ me) eq).trans_lt small) bound
#print axioms fixed_jump

theorem fixed_white (W : WhiteNoise P F) (hl : 1/2 ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f)) (hk : 0 ≤ k)
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    (∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ δ : ℝ≥0, (δ:ℝ) = d → ∀ hd : 0 < δ,
      let Q := Theory05.Walsh.law P (commonW W sf r δ)
      ∀ i, Q.real {w |
        ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
        ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
          ∫ x, ψ x * transform γ f (g i w) x|} < τ) ∧
    (∀ τ : ℝ, 0 < τ → ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
      let Q := Theory05.Walsh.law P (commonW W sf r δ)
      ∀ i, Q.real {w | R < zoomY δ k (X i (r+δ) w)} < τ) := by
  have cuts {τ : ℝ} (hτ : 0 < τ) := cut_both (P:=P) g mg (fun i => (ag i).mono fun _ h => ⟨h.1,h.2.1⟩) hτ
  constructor
  · intro ψ cp sp ε τ he ht
    obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
    filter_upwards [commonW_tests_past hl hg hf sf ha hc k cp sp he (half_pos ht)] with d H
    intro δ hδ hd Q i
    obtain ⟨pr,eq⟩ := w_past W sf r δ me
    letI : IsProbabilityMeasure Q := pr
    exact discard_cond (Q:=Q) (F.le r _ me) (eq.trans_ne pe)
      ((same_compl (F.le r _ me) eq).trans_lt small)
      (H δ hδ P F W r g μ X u sol mg ag E me pe mem i)
  intro τ ht
  obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
  obtain ⟨R,rp,H⟩ := white_tail hk hm (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Q i
  obtain ⟨pr,eq⟩ := w_past W sf r δ me
  letI : IsProbabilityMeasure Q := pr
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ M := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le (ha _ (hwm hwE)).2.2
  have bound := H Ω P F W r δ ⟨NNReal.coe_pos.mpr hd,hδ⟩ sf hf (sol i) E me start
  exact discard_tail (Q:=Q) ht ((same_compl (F.le r _ me) eq).trans_lt small) bound.2
#print axioms fixed_white
end SHEUnified.K3.Fixed