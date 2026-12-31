import Unified.RebaseWhite
import Unified.RebaseJump

/-! Reweighting by initial information preserves the same paths, density
readings, and tested dynamics for both kinds of driving noise. -/
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {B : Set Ω}

theorem RandomPaths.rebase (h : RandomPaths P F α ξ X u) (B : Set Ω) :
    RandomPaths (reweight P B) F α ξ X u := by
  have ha := (Measure.absolutelyContinuous_of_le_smul (reweight_le P B)).ae_le
  refine ⟨h.adapted,ha h.initial,ha h.cadlag,fun e => ha (h.gaussian e),h.predictable,?_⟩
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hprod : (reweight P B).prod ν ≤ (2:ℝ≥0∞) • P.prod ν := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono (reweight_le P B) le_rfl
  exact (Measure.absolutelyContinuous_of_le_smul hprod).ae_le h.leftDensity

theorem Fixed.rebase (h : Fixed X P) (B : Set Ω) : Fixed X (reweight P B) := by
  intro t ht
  obtain ⟨v,hm,hv⟩ := h t ht
  exact ⟨v,hm,(Measure.absolutelyContinuous_of_le_smul (reweight_le P B)).ae_le hv⟩

theorem Dynamics.rebase {f : ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (h : Dynamics P ξ X f I) (B : Set Ω)
    (he : ∀ᵐ ω ∂reweight P B, ∀ t, I t ω = J t ω) :
    Dynamics (reweight P B) ξ X f J := by
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul (reweight_le P B)).ae_le h,he]
    with ω hw hj
  refine ⟨hw.1,fun t => ?_⟩
  rw [← hj t]
  exact hw.2 t

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : Index} {D : MarkedPRM a P F}

theorem WhiteStart.rebase (h : WhiteStart W γ ξ X u) (hB : MeasurableSet[F 0] B) :
    WhiteStart (rebaseWhite W hB) γ ξ X u := by
  refine ⟨⟨h.1.admissible,h.1.paths.rebase B,?_⟩,h.2.rebase B⟩
  intro f hf
  obtain ⟨hl,he⟩ := h.1.equation f hf
  have hp := predictable_integrand h.1.paths.predictable γ
    (hf.1.continuous.measurable.comp measurable_snd)
  refine ⟨white_local_mono (by norm_num) (reweight_le P B) hl,he.rebase B ?_⟩
  filter_upwards [rebase_white_integral W hB hp hl] with ω hw t
  exact congrArg (Real.sqrt 2 * ·) (hw t)

theorem JumpStart.rebase (h : JumpStart D γ ξ X u) (hB : MeasurableSet[F 0] B) :
    JumpStart (rebasePRM D hB) γ ξ X u := by
  refine ⟨⟨h.1.admissible,h.1.paths.rebase B,?_⟩,h.2.rebase B⟩
  intro f hf
  obtain ⟨I,hi,he⟩ := h.1.equation f hf
  exact ⟨I,rebase_compensated D hB hi,he.rebase B (.of_forall fun _ _ => rfl)⟩

end Unified.Shift
