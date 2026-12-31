import Group12Main.ExcessJoin

/- Keep the two unconditional clauses separate from the small
   seminorm estimate, which still uses the excess coupling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local17 Unified.Local17.Physical Unified.Theory06
namespace SHEUnified.ZoomBridge.Literal
universe v

def BoundedEquicontinuous (K : Law) (k b : ℝ) : Prop :=
  (∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ f : FM → ℝ, Test f →
    (∀ μ, Integrable f (full K k s μ)) ∧ Test (act (full K k s) f) ∧
      combined (act (full K k s) f) ≤ D * combined f) ∧
  ∀ L A ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ μ ν : Vague.Part L, dist (Vague.embed L μ) (Vague.embed L ν) < η →
    ∀ f : FM → ℝ, Test f → combined f ≤ A →
      |act (full K k b) f μ.val - act (full K k b) f ν.val| < ε

theorem bounded_equicontinuous {α γ b : ℝ} {K : Law}
    (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    BoundedEquicontinuous K (powerIndex α γ) b := by
  refine ⟨uniform_combined a hb,?_⟩
  intro L A ε he
  obtain ⟨η,hη,cmp⟩ := Group12.Slice.actual_image a hb L A (ε/2) (half_pos he)
  refine ⟨η,hη,?_⟩
  intro μ ν near f h le
  obtain ⟨n,s,hn,hs,sum,dom,osc⟩ := exact_bound h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have out := cmp μ ν near (cut f) mc ⟨n,s,hn,hs,sum.trans le,dom,osc⟩
  rw [restored h.2.1] at out
  exact out.trans_lt (half_lt_self he)

theorem full_modulus {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ K : Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1, BoundedEquicontinuous K (powerIndex α γ) b := by
  obtain ⟨K,hk,uniq,_⟩ := ZoomHits.zoom_boundary_hits_power.{v} ha hg
  exact ⟨K,hk,original_family hg uniq,fun _ hb => bounded_equicontinuous hk hb⟩

theorem zoom_smoothing_of_drivers {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (h : Group12.Increment.ExcessCoupling α γ) :
    ∃ K : Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,hk,orig,_⟩ := full_modulus.{v} ha hg
  exact ⟨K,hk,orig,fun _ hb => paper_of_local hk hb
    (Group12.Increment.local_actual hk (Group12.Increment.windows_of_drivers hg h) hb)⟩

end SHEUnified.ZoomBridge.Literal
end

#print SHEUnified.ZoomBridge.Literal.BoundedEquicontinuous
#check @SHEUnified.ZoomBridge.Literal.full_modulus
#print axioms SHEUnified.ZoomBridge.Literal.full_modulus
#check @SHEUnified.ZoomBridge.Literal.zoom_smoothing_of_drivers
#print axioms SHEUnified.ZoomBridge.Literal.zoom_smoothing_of_drivers
