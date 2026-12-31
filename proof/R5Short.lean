import R5Actual
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized Local16
universe v

def Short (α γ j q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
    ∀ {μ : FiniteMeasure ℝ}, SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
      ∀ D δ y : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ D-δ → D ≤ 128 →
        let a := heat μ D y
        ∃ V : Ω → ℝ, Integrable (fun z => |V z|^q) P ∧
          (∫ z, |V z|^q ∂P)^(1/q) ≤ C*δ^((1-j/2)/α) ∧
          ∀ s ∈ Set.Icc 0 δ, ∀ᵐ z ∂P,
            |heat (U s.toNNReal z) (D-s) y-a| / (1+a) ≤ V z

set_option maxHeartbeats 900000
theorem initial_of_short {α γ j q : ℝ} (hα : 0 < α) (hj : j < 2) (hq : 0 < q)
    (μ : FiniteMeasure ℝ) (short : Short.{v} α γ j q) : InitialMoment.{v} α γ q μ := by
  obtain ⟨C,hC,s⟩ := short
  have hh := high_pos μ
  refine ⟨(1+high μ)^q*C^q,by positivity,?_⟩
  intro Ω m P ip F fr fc U f d ξ hξ A ho hbnd hf sol u y hu hu' hy X
  have dp : 0 < u-1 := by linarith
  have du : u-1 ≤ 1 := by linarith
  obtain ⟨V,vi,vm,vh⟩ := s sol u (u-1) y dp du (by linarith) (by linarith)
  have v₀ : 0 ≤ ∫ z, |V z|^q ∂P := integral_nonneg fun _ => by positivity
  have v₁ : (∫ z, |V z|^q ∂P)^(1/q) ≤ C :=
    vm.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one dp.le du
      (div_nonneg (by linarith) hα.le)))
  have v₂ := Real.rpow_le_rpow (by positivity) v₁ hq.le
  rw [← Real.rpow_mul v₀,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one] at v₂
  have a₀ : 0 ≤ heat μ u y := integral_nonneg (fun _ => heatKernel_nonneg _ _)
  have hi := vi.const_mul ((1+high μ)^q)
  have h : (fun z => |X z-heat μ u y|^q) ≤ᵐ[P] (fun z => (1+high μ)^q*|V z|^q) := by
    filter_upwards [vh (u-1) ⟨dp.le,le_rfl⟩] with z hz
    rw [sub_sub_cancel] at hz
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq.le
    rw [mul_comm]
    exact ((div_le_iff₀ (by positivity : 0 < 1+heat μ u y)).mp
      (hz.trans (le_abs_self _))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (upper μ hu.le y)) (abs_nonneg _))
  have ix := (means sol hu (by norm_num : (0:ℝ)<1) y).1
  have ix' : Integrable (fun z => |X z-heat μ u y|^q) P := by
    have mx : AEStronglyMeasurable X P := ix.aestronglyMeasurable
    refine hi.mono' ?_ ?_
    · fun_prop
    filter_upwards [h] with z hz
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨ix',(integral_mono_ae ix' hi h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left v₂ (by positivity)
#print axioms initial_of_short
end RectangleScreen
