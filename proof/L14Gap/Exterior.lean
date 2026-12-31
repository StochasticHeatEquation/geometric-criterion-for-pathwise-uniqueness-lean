import L14Gap.Light
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open SHEUnified.Group12 SHEUnified.Group12.Increment SHEUnified.ZoomBridge
open SHEUnified.Group12.Drift (occ_meas translated_heat)
namespace SHEUnified.L14Gap
variable {i : Option Stable.Index} {γ L b : ℝ} {ν δ : FM}


local notation "mom" => Unified.Local17.Physical.moment
def localized (k b η : ℝ) (μ ν : FM) :=
  gap μ ν < 1 ∧
  η^8 * gap μ ν < b^(-k) * mom (variation μ ν) (1+127*b) ∧ ¬light k b μ ν

theorem step_exterior (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (η : ℝ) {μ ν : FM} (le : ν.toMeasure ≤ μ.toMeasure) (ne : μ ≠ ν)
    (h : 1 ≤ gap μ ν ∨ b^(-powerIndex (orderedAlpha i) γ) * mom (variation μ ν)
              (1+127*b) ≤ η^8 * gap μ ν) :
    quarterStep (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b η 1 μ ν := by
  let k := powerIndex (orderedAlpha i) γ
  obtain ⟨_,p,⟨pr,x,y,ord⟩,_⟩ := ordered_pair_output hg
    (Theory09.ordered_power_weak_family hg) le ne hb.1 k
  refine ⟨p,pr,x,y,ord,?_⟩
  have gp := gap_pos ne
  rcases h with large | far
  · refine ⟨∅,MeasurableSet.empty,?_,?_⟩
    · rw [setIntegral_empty]
      exact mul_nonneg (by positivity) gp.le
    · rw [compl_empty,probReal_univ,one_mul]
      exact Real.one_le_rpow large (by norm_num)
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have heat := fun ξ => ((actual_states (ordered_actual.{0} hg)).1 ξ).heat b bi
  have av := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd x y le ord).2.1
  refine ⟨univ,MeasurableSet.univ,?_,?_⟩
  · rw [setIntegral_univ]
    exact av.trans_le far
  · rw [compl_univ,measureReal_empty,one_mul]
    exact Real.rpow_nonneg gp.le _

theorem enlarge {K : Law} {k η C D : ℝ} {μ ν : FM}
    (s : quarterStep K k b η C μ ν) (h : C ≤ D) : quarterStep K k b η D μ ν := by
  obtain ⟨p,pr,x,y,ord,G,mG,e,bad⟩ := s
  exact ⟨p,pr,x,y,ord,G,mG,e,bad.trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (tail_nonneg _ _) _))⟩

theorem outside_localized (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex (orderedAlpha i) γ
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : FM,
    ν.toMeasure ≤ μ.toMeasure → μ ≠ ν → ¬localized k b η μ ν →
    quarterStep (orderedKernel.{0} i hg) k b η C μ ν := by
  intro k η he
  obtain ⟨C,hc,step⟩ := step_light hg hb η he
  refine ⟨max 1 C,zero_le_one.trans (le_max_left ..),?_⟩
  intro μ ν le ne easy
  by_cases hl : light k b μ ν
  · exact enlarge (step μ ν le ne hl) (le_max_right ..)
  refine enlarge (step_exterior hg hb η le ne ?_) (le_max_left ..)
  by_contra! bad
  exact easy ⟨bad.1,bad.2,hl⟩

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.step_exterior
#print axioms SHEUnified.L14Gap.outside_localized
