import Group12.Assembly
import Group12Main.WideBridge
import Group12Main.Smooth

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v


/-- A survival bound at the single dyadic ratio suffices for all spectral conclusions. -/
theorem spectral_from_local_survival {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1)
    (surv : ∀ K, actualLaw.{0} K α γ → localSurvival K (powerIndex α γ) (1/1024)) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G :=
  spectral_from_inputs.{v} ha hg surv
    (fun _ a => Slice.actual_image a (by constructor <;> norm_num))
    (fun _ a => actual_one_step_family a)

theorem spectral_from_physical {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1)
    (surv : ∀ i : Option Stable.Index, orderedAlpha i = α →
      ∃ w : OrderedWeakFamily.{0} i γ, originalSurvival w) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G := by
  apply spectral_from_local_survival.{v} ha hg
  intro K a
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨i,h,rfl,rfl,_⟩
  · obtain ⟨w,occ⟩ := surv none rfl
    exact ordered_local_survival h w occ (by constructor <;> norm_num)
  · obtain ⟨w,occ⟩ := surv (some i) rfl
    exact ordered_local_survival h w occ (by constructor <;> norm_num)

end SHEUnified.Group12
end
#check @SHEUnified.Group12.spectral_from_local_survival
#print axioms SHEUnified.Group12.spectral_from_local_survival
#check @SHEUnified.Group12.spectral_from_physical
#print axioms SHEUnified.Group12.spectral_from_physical
