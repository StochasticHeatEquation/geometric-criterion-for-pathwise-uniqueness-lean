import K3Zero
import Actual.FullSolution
import Unified.Local18.SolutionZero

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

open Unified.Theory06.Vague Physical SHEClosed.Actual.Regularity
variable {γ ε M : ℝ} {A : Set (ℝ → ℝ)}
theorem uniform_weak_jump {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d → ∀ hd : 0 < δ,
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (r : ℝ≥0),
      let V := shiftedD D r
      let B := remove a 0 δ hd f.continuous sf hf
      let Q := P.withDensity (fun w => ENNReal.ofReal (L V B w))
      ∀ (g : Fin 2 → Ω → ℝ → ℝ)
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, LocalWeakSolution D γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → P B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∀ i, (Q[|B₀]).real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) (exponent a.val γ) 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ ∧
      (Q[|B₀]).real {w | R < zoomY δ (exponent a.val γ) (X i (r+δ) w)} < τ := by
  obtain ⟨R,rp,H⟩ := uniform_jump hl hg' hf sf ha hc cp sp he ht
  refine ⟨R,rp,?_⟩
  filter_upwards [H,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d h hδ
  intro δ e hd Ω m P _ F _ _ D r V B Q g μ X u sol mg ag E me pe mem i
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact null_bounds ((cond_absolutelyContinuous (s:=E)).trans pq) (jump_null (sol i) z)
      (ag i) hf hg' cp ⟨NNReal.coe_pos.mpr hd,e.trans_le (le_of_lt hδ)⟩ e rp he ht
  exact h δ e hd P F D r (fun _ => g i) (fun _ => μ i) (fun _ => X i) (fun _ => u i)
    (fun _ => (stable_iff z).mpr (sol i)) (fun _ => mg i) (fun _ => ag i)
    E me pe (fun _ => mem i) 0
#print axioms uniform_weak_jump
theorem uniform_weak_white (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d → ∀ hd : 0 < δ,
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      ,
      let Q := Theory05.Walsh.law P (squareW W sf r δ)
      ∀ (g : Fin 2 → Ω → ℝ → ℝ) 
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.WeakSolution W γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → P B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∀ i, (Q[|B₀]).real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) (exponent 2 γ) 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ ∧
      (Q[|B₀]).real {w | R < zoomY δ (exponent 2 γ) (X i (r+δ) w)} < τ := by
  obtain ⟨R,rp,H⟩ := uniform_white hl hg' hf sf ha hc cp sp he ht
  refine ⟨R,rp,?_⟩
  filter_upwards [H,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d h hδ
  intro δ e hd Ω m P _ F _ _ W r Q g μ X u sol mg ag E me pe mem i
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact null_bounds ((cond_absolutelyContinuous (s:=E)).trans pq) (white_null (sol i) z)
      (ag i) hf hg' cp ⟨NNReal.coe_pos.mpr hd,e.trans_le (le_of_lt hδ)⟩ e rp he ht
  exact h δ e hd P F W r (fun _ => g i) (fun _ => μ i) (fun _ => X i) (fun _ => u i)
    (fun _ => (gaussian_iff z).mpr (sol i)) (fun _ => mg i) (fun _ => ag i)
    E me pe (fun _ => mem i) 0
#print axioms uniform_weak_white
end SHEUnified.K3.Fixed