import Group15V2.Halfline
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

theorem semigroup {H : Set ℝ} {d s t : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    (∫ y, killed H d s x y * killed H d t y z) = killed H d (s+t) x z := by
  classical
  by_cases hx : x ∈ H
  swap
  · simp [killed,hx]
  by_cases hz : z ∈ H
  swap
  · simp [killed,hz]
  have mh : MeasurableSet H := by
    rcases side with rfl|rfl
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  let a := fun y => heatKernel s (x-y) * heatKernel t (y-z) -
    heatKernel s (2*d-x-y) * heatKernel t (y-z)
  have ha : Integrable a := (integrable_heatKernel_mul_heatKernel hs ht x z).sub
    (integrable_heatKernel_mul_heatKernel hs ht (2*d-x) z)
  have eq : (fun y => killed H d s x y * killed H d t y z) =ᵐ[volume]
      fun y => H.indicator a y + Hᶜ.indicator a (2*d-y) := by
    filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ d from by simp [ae_iff]] with y hy
    have e : 2*d-y ∈ Hᶜ ↔ y ∈ H := by
      rcases side with rfl|rfl <;> simp only [mem_compl_iff,mem_Ioi,mem_Iio] <;> constructor <;>
        intro h <;> rcases lt_or_gt_of_ne hy with h'|h' <;> linarith
    by_cases h : y ∈ H
    · rw [indicator_of_mem h,indicator_of_mem (e.mpr h)]
      have e₁ : heatKernel s (x-(2*d-y)) = heatKernel s (2*d-x-y) := by
        rw [show x-(2*d-y) = -(2*d-x-y) by ring,heatKernel_neg]
      have e₂ : heatKernel s (2*d-x-(2*d-y)) = heatKernel s (x-y) := by
        rw [show 2*d-x-(2*d-y) = -(x-y) by ring,heatKernel_neg]
      simp only [killed,hx,h,hz,ite_true,and_self,a,e₁,e₂]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem (mt e.mp h)]
      simp [killed,h]
  rw [integral_congr_ae eq,integral_add (ha.indicator mh)
    ((ha.indicator mh.compl).comp_sub_left (2*d)),integral_sub_left_eq_self,
    integral_indicator mh,integral_indicator mh.compl,integral_add_compl mh ha]
  unfold a
  rw [integral_sub (integrable_heatKernel_mul_heatKernel hs ht x z)
    (integrable_heatKernel_mul_heatKernel hs ht (2*d-x) z),
    integral_heatKernel_mul_heatKernel hs ht,integral_heatKernel_mul_heatKernel hs ht]
  simp [killed,hx,hz]
end Group15V2.Halfline
