import Group12.Auxiliary
import Group12.Extension
import Unified.DotTakeover.ShortRatios.ZoomBridge.ShortAll

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v


def WidePrices (K : Law) (k ρ : ℝ) : Prop :=
  ∀ D : ℝ, 128 ≤ D → ∃ B : ℝ, 0 ≤ B ∧
    ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
        readQ K focus k s (otherWeight D l m) μ ≤
          B * s^ρ * (wide μ + otherWeight D l m μ)

/-- The state type is the subtype of all nonzero finite measures. -/
theorem literal_norm {K : Law} {k b ρ : ℝ} {H : FM → ℝ}
    (h : Common K k b ρ H) : (⨆ μ : State, H μ.val / wide μ.val) = 1 := by
  letI : Nonempty State := ⟨Ratio.atom⟩
  obtain ⟨_,_,_,dom,norm,_⟩ := h
  have lub : IsLUB (range fun μ : State => H μ.val / wide μ.val) 1 := by
    have e : (fun μ : State => H μ.val / wide μ.val) =
        (fun μ : State => |H μ.val| / V μ) := by
      funext μ
      rw [abs_of_nonneg (dom μ.val).1]
      exact congrArg (fun y => H μ.val / y) (weight_formula μ).symm
    rw [e]
    exact norm
  exact (isLUB_ciSup (show BddAbove (range fun μ : State => H μ.val / wide μ.val) from
    ⟨1,lub.1⟩)).unique lub

/-- H here is the paper's F. The hitting function H of the paper occurs as
ZoomHits.H K 1 inside Common. All clauses use this same K, ρ and H. -/
def PaperWitness (α γ : ℝ) (K : Law) (ρ : ℝ) (H : FM → ℝ)
    (G : Measure ℝ → ℝ) : Prop :=
  actualLaw.{0} K α γ ∧ (∀ J, actualLaw.{v} J α γ → J = K) ∧
  ZoomBridge.OriginalFamily.{v} K α γ ∧
  Common K (powerIndex α γ) (1/1024) ρ H ∧
  (⨆ μ : State, H μ.val / wide μ.val) = 1 ∧
  (1/1024 : ℝ) = (1/2:ℝ)^10 ∧
  (∀ μ : FM, G μ.toMeasure = H μ) ∧ Extension.Levels G ∧
  WidePrices K (powerIndex α γ) ρ

/-- Only one ratio is needed for the compactness and survival inputs. -/
theorem spectral_from_inputs {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (surv : ∀ K, actualLaw.{0} K α γ → localSurvival K (powerIndex α γ) (1/1024))
    (sm : ∀ K, actualLaw.{0} K α γ →
      Slice.ImageModulus K (powerIndex α γ) (1/1024))
    (drift : ∀ K, actualLaw.{0} K α γ →
      ∀ D : ℝ, 128 ≤ D → one_step_family K (powerIndex α γ) D) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G := by
  obtain ⟨K,actual,uniq,_⟩ := ZoomHits.zoom_boundary_hits_power.{v} ha hg
  have sb := sm K actual
  have tests := Slice.tests_of_image actual (b := 1/1024) (by constructor <;> norm_num) sb
  obtain ⟨f,disc,pos,common⟩ :=
    common_spectral actual ⟨by norm_num,le_rfl⟩ (surv K actual) tests
  obtain ⟨G,agrees,levels⟩ := Extension.global_extension common (by constructor <;> norm_num) sb
  exact ⟨K,_,_,G,actual,uniq,ZoomBridge.original_family hg uniq,common,literal_norm common,
    by norm_num,agrees,levels,auxiliary_prices actual common (drift K actual)⟩

end SHEUnified.Group12
end
#print SHEUnified.Group12.Common
#print SHEUnified.Group12.WidePrices
#print SHEUnified.Group12.PaperWitness
#check @SHEUnified.Group12.literal_norm
#print axioms SHEUnified.Group12.literal_norm
#check @SHEUnified.Group12.spectral_from_inputs
#print axioms SHEUnified.Group12.spectral_from_inputs
