import K3UniformWeak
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

theorem common_short_weak_jump {a : Index} (D : MarkedPRM a P F) (hl : 1/a.val ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, LocalWeakSolution D γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    Result P F r a.val γ f g X
      (fun δ hd => L (shiftedD D r) (remove a 0 δ hd f.continuous sf hf))
      (fun δ hd => Real.exp ((Unified.Stable.intensity a).real
        (remove a 0 δ hd f.continuous sf hf).carrier)) := by
  have hk := (exponent_pos a.property.1 a.property.2.le hg).le
  have cuts {τ : ℝ} (hτ : 0 < τ) := cut_both (P:=P) g mg (fun i => (ag i).mono fun _ h => ⟨h.1,h.2.1⟩) hτ
  refine ⟨fun δ hd => ⟨jump_moments D sf hf r δ hd,(n_past D sf hf r δ hd (@MeasurableSet.univ Ω (F r))).1⟩,?_,?_⟩
  · intro ψ cp sp ε τ he ht
    obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
    obtain ⟨_,_,H⟩ := uniform_weak_jump hl hg hf sf ha hc cp sp he (half_pos ht)
    filter_upwards [H] with d h
    intro δ hδ hd Q i
    obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
    letI : IsProbabilityMeasure Q := pr
    exact discard_cond (Q:=Q) (F.le r _ me) (eq.trans_ne pe)
      ((same_compl (F.le r _ me) eq).trans_lt small)
      (h δ hδ hd P F D r g μ X u sol mg ag E me pe mem i).1
  intro τ ht
  obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
  obtain ⟨R,rp,H⟩ := stable_tail_actual hk hm (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Q i
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (null_bounds (k:=exponent a.val γ) (ψ:=fun _ => (0:ℝ))
      pq (jump_null (sol i) z) (ag i) hf hg continuous_const
      (δ:=δ) ⟨NNReal.coe_pos.mpr hd,hδ⟩ rfl rp zero_lt_one ht).2
  obtain ⟨pr,eq⟩ := n_past D sf hf r δ hd me
  letI : IsProbabilityMeasure Q := pr
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ M := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le (ha _ (hwm hwE)).2.2
  have bound := H Ω P F D r δ hd ⟨NNReal.coe_pos.mpr hd,hδ⟩ sf hf ((stable_iff z).mpr (sol i)) E me start
  exact discard_tail (Q:=Q) ht ((same_compl (F.le r _ me) eq).trans_lt small) bound
#print axioms common_short_weak_jump
theorem common_short_weak_white (W : WhiteNoise P F) (hl : 1/2 ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, Gaussian.WeakSolution W γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    Result P F r 2 γ f g X
      (fun δ _ => squareW W sf r δ)
      (fun δ _ => Real.exp (budget (-⇑f) 1 1 δ)) := by
  have hk := (exponent_pos (show (1:ℝ) < 2 by norm_num) le_rfl hg).le
  have cuts {τ : ℝ} (hτ : 0 < τ) := cut_both (P:=P) g mg (fun i => (ag i).mono fun _ h => ⟨h.1,h.2.1⟩) hτ
  refine ⟨fun δ hd => ⟨square_moments W sf r δ,(sq_past W sf r δ (@MeasurableSet.univ Ω (F r))).1⟩,?_,?_⟩
  · intro ψ cp sp ε τ he ht
    obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
    obtain ⟨_,_,H⟩ := uniform_weak_white hl hg hf sf ha hc cp sp he (half_pos ht)
    filter_upwards [H] with d h
    intro δ hδ hd Q i
    obtain ⟨pr,eq⟩ := sq_past W sf r δ me
    letI : IsProbabilityMeasure Q := pr
    exact discard_cond (Q:=Q) (F.le r _ me) (eq.trans_ne pe)
      ((same_compl (F.le r _ me) eq).trans_lt small)
      (h δ hδ hd P F W r g μ X u sol mg ag E me pe mem i).1
  intro τ ht
  obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
  obtain ⟨R,rp,H⟩ := white_square_tail hk hm (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Q i
  by_cases z : μ i = 0
  · have pq : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (null_bounds (k:=exponent 2 γ) (ψ:=fun _ => (0:ℝ))
      pq (white_null (sol i) z) (ag i) hf hg continuous_const
      (δ:=δ) ⟨NNReal.coe_pos.mpr hd,hδ⟩ rfl rp zero_lt_one ht).2
  obtain ⟨pr,eq⟩ := sq_past W sf r δ me
  letI : IsProbabilityMeasure Q := pr
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ M := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le (ha _ (hwm hwE)).2.2
  have bound := H Ω P F W r δ ⟨NNReal.coe_pos.mpr hd,hδ⟩ sf hf ((gaussian_iff z).mpr (sol i)) E me start
  exact discard_tail (Q:=Q) ht ((same_compl (F.le r _ me) eq).trans_lt small) bound.2
#print axioms common_short_weak_white
end SHEUnified.K3.Fixed