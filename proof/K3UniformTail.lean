import K3CommonWeak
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

theorem uniform_tail_white (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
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
    ∀ i, (Q[|B₀]).real {w | R < zoomY δ (exponent 2 γ) (X i (r+δ) w)} < τ := by
  have hk := (exponent_pos (show (1:ℝ) < 2 by norm_num) le_rfl hg').le
  obtain ⟨R,rp,H⟩ := white_square_tail hk (abs_nonneg M) (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Ω m P _ F _ _ W r Q g μ X u sol mg ag E me pe mem i
  have hr : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2) := ⟨NNReal.coe_pos.mpr hd,hδ⟩
  obtain ⟨pr,eq⟩ := sq_past W sf r δ me
  letI : IsProbabilityMeasure Q := pr
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (null_bounds (k:=exponent 2 γ) (ψ:=fun _ => (0:ℝ))
      ((cond_absolutelyContinuous (s:=E)).trans pq) (white_null (sol i) z)
      (ag i) hf hg' continuous_const hr rfl rp zero_lt_one ht).2
  refine cond_tail ht (F.le r _ me) (eq.trans_ne pe) ?_
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ |M| := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le
      ((ha _ (hwm hwE)).2.2.trans (le_abs_self M))
  exact (H Ω P F W r δ hr sf hf ((gaussian_iff z).mpr (sol i)) E me start).2
#print axioms uniform_tail_white
theorem uniform_tail_jump {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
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
    ∀ i, (Q[|B₀]).real {w | R < zoomY δ (exponent a.val γ) (X i (r+δ) w)} < τ := by
  have hk := (exponent_pos a.property.1 a.property.2.le hg').le
  obtain ⟨R,rp,H⟩ := stable_tail_actual hk (abs_nonneg M) (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Ω m P _ F _ _ D r V B Q g μ X u sol mg ag E me pe mem i
  have hr : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2) := ⟨NNReal.coe_pos.mpr hd,hδ⟩
  obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
  letI : IsProbabilityMeasure Q := pr
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (null_bounds (k:=exponent a.val γ) (ψ:=fun _ => (0:ℝ))
      ((cond_absolutelyContinuous (s:=E)).trans pq) (jump_null (sol i) z)
      (ag i) hf hg' continuous_const hr rfl rp zero_lt_one ht).2
  refine cond_tail ht (F.le r _ me) (eq.trans_ne pe) ?_
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ |M| := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le
      ((ha _ (hwm hwE)).2.2.trans (le_abs_self M))
  exact (H Ω P F D r δ hd hr sf hf ((stable_iff z).mpr (sol i)) E me start)
#print axioms uniform_tail_jump
end SHEUnified.K3.Fixed