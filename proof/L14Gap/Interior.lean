import L14Gap.Exterior
import ZoomBridge.Smoothing
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open SHEUnified.Group12 SHEUnified.Group12.Increment SHEUnified.ZoomBridge
open SHEUnified.Group12.Drift (occ_meas translated_heat)
namespace SHEUnified.L14Gap
variable {i : Option Stable.Index} {γ L b : ℝ} {ν δ : FM}


open SHEUnified.ZoomBridge.Literal
universe v
variable {K : Law} {α : ℝ}

def interior (K : Law) (k b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : FM,
    ν.toMeasure ≤ μ.toMeasure → μ ≠ ν → localized k b η μ ν →
    quarterStep K k b η C μ ν

theorem gate_of_interior (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (h : interior (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b) :
    quarterGate (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  intro η he
  obtain ⟨C,hc,step⟩ := outside_localized hg hb η he
  obtain ⟨D,_,hard⟩ := h η he
  refine ⟨max C D,hc.trans (le_max_left ..),?_⟩
  intro μ ν le ne
  by_cases hl : localized (powerIndex (orderedAlpha i) γ) b η μ ν
  · exact enlarge (hard μ ν le ne hl) (le_max_right ..)
  exact enlarge (step μ ν le ne hl) (le_max_left ..)

theorem smooth_interior (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (h : interior K (powerIndex α γ) b) :
    Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)) := by
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  apply smoothing_of_quarter bi (fun μ => ((actual_states a).1 μ).heat b bi)
  rcases a with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact gate_of_interior (i:=none) hg hb h
  exact gate_of_interior (i:=some e) hg hb h

theorem exterior_estimate (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex (orderedAlpha i) γ
    let K := orderedKernel.{0} i hg
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : FM,
    ν.toMeasure ≤ μ.toMeasure → μ ≠ ν → ¬localized k b (ε / (priceH b k+2)) μ ν →
    ∀ f : FM → ℝ, Test f →
    |act (full K k b) f μ - act (full K k b) f ν| ≤
      (ε * seminorm f + C * weighted f) * charge μ ν := by
  intro k K ε he
  have pb : 0 < priceH b k := by unfold priceH; have := hb.1; positivity
  let η := ε / (priceH b k+2)
  have ep : 0 < η := by unfold η; positivity
  obtain ⟨C,hc,step⟩ := outside_localized hg hb η ep
  refine ⟨2*(priceH b k+1+C),by positivity,?_⟩
  intro μ ν le ne hl f hf
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have heat := fun ξ => ((actual_states (ordered_actual.{0} hg)).1 ξ).heat b bi
  obtain ⟨hn,hp,dom,osc⟩ := sharp hf
  have mc : Measurable (cut f) := hf.1.comp measurable_subtypeVal
  have out := quarter_smooth bi heat ep le ne (step μ ν le ne hl) mc hn hp dom osc
  dsimp only at out
  rw [restored hf.2.1, show η * (priceH b k + 2) = ε from div_mul_cancel₀ _ (by positivity)] at out
  exact out

theorem exact_of_smooth (a : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (sm : Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8))) :
    let k := powerIndex α γ
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FM → ℝ, Test f →
      seminorm (act (full K k b) f) ≤ ε * seminorm f + C * weighted f := by
  intro k ε he
  obtain ⟨C,hC,cmp⟩ := sm ε he
  refine ⟨C,hC,?_⟩
  intro f h
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  obtain ⟨hn,hp,dom,osc⟩ := sharp h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have out := cmp (cut f) (weighted f) (seminorm f) mc hn hp dom osc
  rw [← cut_action a bi h] at out
  have z : act (full K (powerIndex α γ) b) f 0 = 0 := by rw [full_cut a bi h,restoreZero_zero]
  obtain ⟨x⟩ := inhabited_state
  let _ : Nonempty Distinct := ⟨⟨(x.val,0),x.property⟩⟩
  exact ciSup_le (difference_estimate z out)

theorem paper_of_smooth {α γ b : ℝ} {K : Law}
    (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (sm : Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8))) :
    PaperSmoothing K (powerIndex α γ) b := by
  refine ⟨uniform_combined a hb,exact_of_smooth a hb sm,?_⟩
  intro L A ε he
  obtain ⟨η,hη,cmp⟩ := Group12.Slice.actual_image a hb L A (ε/2) (half_pos he)
  refine ⟨η,hη,?_⟩
  intro μ ν near f h le
  obtain ⟨n,s,hn,hs,sum,dom,osc⟩ := exact_bound h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have out := cmp μ ν near (cut f) mc ⟨n,s,hn,hs,sum.trans le,dom,osc⟩
  rw [restored h.2.1] at out
  exact out.trans_lt (half_lt_self he)


end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.exterior_estimate
#print axioms SHEUnified.L14Gap.smooth_interior
#print axioms SHEUnified.L14Gap.paper_of_smooth
