import ZoomBridge.LiteralNorm
import Unified.DotTakeover.ShortRatios.ZoomBridge.ShortAll
import Group12Main.Smooth

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local17 Unified.Local17.Physical Unified.Theory06
namespace SHEUnified.ZoomBridge.Literal
universe v

/-- Functions on the full finite-measure space, each with the zero boundary value.
One modulus applies to a whole ball and all finite points on the stated level. -/
def PaperSmoothing (K : Law) (k b : ℝ) : Prop :=
  (∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ f : FM → ℝ, Test f →
    (∀ μ, Integrable f (full K k s μ)) ∧ Test (act (full K k s) f) ∧
      combined (act (full K k s) f) ≤ D * combined f) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FM → ℝ, Test f →
    seminorm (act (full K k b) f) ≤ ε * seminorm f + C * weighted f) ∧
  ∀ L A ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ μ ν : Vague.Part L, dist (Vague.embed L μ) (Vague.embed L ν) < η →
    ∀ f : FM → ℝ, Test f → combined f ≤ A →
      |act (full K k b) f μ.val - act (full K k b) f ν.val| < ε

theorem paper_of_local {α γ b : ℝ} {K : Law}
    (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (surv : localSurvival K (powerIndex α γ) b) :
    PaperSmoothing K (powerIndex α γ) b := by
  refine ⟨uniform_combined a hb,exact_smoothing a hb surv,?_⟩
  intro L A ε he
  obtain ⟨η,hη,cmp⟩ := Group12.Slice.actual_image a hb L A (ε/2) (half_pos he)
  refine ⟨η,hη,?_⟩
  intro μ ν near f h le
  obtain ⟨n,s,hn,hs,sum,dom,osc⟩ := exact_bound h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have out := cmp μ ν near (cut f) mc ⟨n,s,hn,hs,sum.trans le,dom,osc⟩
  rw [restored h.2.1] at out
  exact out.trans_lt (half_lt_self he)

theorem zoom_smoothing_all {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (surv : ∀ i : Option Stable.Index, orderedAlpha i = α →
      ∃ w : OrderedWeakFamily.{0} i γ, originalSurvival w) :
    ∃ K : Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,a,uniq,_⟩ := ZoomHits.zoom_boundary_hits_power.{v} ha hg
  refine ⟨K,a,original_family hg uniq,?_⟩
  intro b hb
  apply paper_of_local a hb
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨i,h,rfl,rfl,_⟩
  · obtain ⟨w,occ⟩ := surv none rfl
    exact ordered_local_survival h w occ hb
  · obtain ⟨w,occ⟩ := surv (some i) rfl
    exact ordered_local_survival h w occ hb

end SHEUnified.ZoomBridge.Literal
end
#print SHEUnified.ZoomBridge.Literal.PaperSmoothing
#check @SHEUnified.ZoomBridge.Literal.paper_of_local
#print axioms SHEUnified.ZoomBridge.Literal.paper_of_local
#check @SHEUnified.ZoomBridge.Literal.zoom_smoothing_all
#print axioms SHEUnified.ZoomBridge.Literal.zoom_smoothing_all
