import K3CommonShort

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
variable {γ ε M : ℝ} {A : Set (ℝ → ℝ)}

theorem cond_tail [IsProbabilityMeasure Q] {B : Set Ω} {τ : ℝ} (ht : 0 < τ)
    (me : MeasurableSet E) (pe : Q E ≠ 0)
    (b : Q (B ∩ E) ≤ ENNReal.ofReal (τ/2) * Q E) :
    (Q[|E]).real B < τ := by
  have bd : Q[B|E] ≤ ENNReal.ofReal (τ/2) := by
    rw [cond_apply me,inter_comm]
    refine (mul_le_mul_right b _).trans_eq ?_
    rw [mul_left_comm,ENNReal.inv_mul_cancel pe (measure_ne_top Q E),mul_one]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top bd).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (half_lt_self ht)
#print axioms cond_tail
theorem uniform_jump {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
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
      (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i)),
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
  have hk := (exponent_pos a.property.1 a.property.2.le hg').le
  obtain ⟨R,rp,H⟩ := stable_tail_actual hk (abs_nonneg M) (half_pos ht)
  refine ⟨R,rp,?_⟩
  filter_upwards [commonN_tests_past hl hg' hf sf ha hc (exponent a.val γ) cp sp he ht,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d h hδ
  intro δ e hd Ω m P _ F _ _ D r V B Q g μ X u sol mg ag E me pe mem i
  have hr : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2) := ⟨NNReal.coe_pos.mpr hd,e.trans_le (le_of_lt hδ)⟩
  obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
  letI : IsProbabilityMeasure Q := pr
  refine ⟨h δ e hd P F D r g μ X u sol mg ag E me pe mem i,
    cond_tail ht (F.le r _ me) (eq.trans_ne pe) ?_⟩
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ |M| := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le
      ((ha _ (hwm hwE)).2.2.trans (le_abs_self M))
  exact (H Ω P F D r δ hd hr sf hf (sol i) E me start)
#print axioms uniform_jump
theorem uniform_white (hl : 1/2 ≤ γ) (hg' : γ < 1)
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
      (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i)),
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
  have hk := (exponent_pos (show (1:ℝ) < 2 by norm_num) le_rfl hg').le
  obtain ⟨R,rp,H⟩ := white_square_tail hk (abs_nonneg M) (half_pos ht)
  refine ⟨R,rp,?_⟩
  filter_upwards [squareW_tests_past hl hg' hf sf ha hc (exponent 2 γ) cp sp he ht,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d h hδ
  intro δ e hd Ω m P _ F _ _ W r Q g μ X u sol mg ag E me pe mem i
  have hr : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2) := ⟨NNReal.coe_pos.mpr hd,e.trans_le (le_of_lt hδ)⟩
  obtain ⟨pr,eq⟩ := sq_past W sf r δ me
  letI : IsProbabilityMeasure Q := pr
  refine ⟨h δ e P F W r g μ X u sol mg ag E me pe mem i,
    cond_tail ht (F.le r _ me) (eq.trans_ne pe) ?_⟩
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ |M| := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le
      ((ha _ (hwm hwE)).2.2.trans (le_abs_self M))
  exact (H Ω P F W r δ hr sf hf (sol i) E me start).2
#print axioms uniform_white
end SHEUnified.K3.Fixed