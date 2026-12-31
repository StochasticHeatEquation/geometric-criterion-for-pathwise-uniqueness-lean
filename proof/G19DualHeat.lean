import Actual.HeatGenerator
import Unified.ConvPair
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.Limit
open SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Triangle
set_option maxHeartbeats 600000
variable (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (q : ℝ)

/-- Coordinate representative on the positive time strip. -/
def dualBody (z : ℝ × ℝ) : ℝ :=
  f z.2 - (1/2:ℝ) * ((q - z.1) * SHEClosed.Actual.second f hf z.2)

def dualMask (z : ℝ × ℝ) : ℝ :=
  if z.1 ∈ Ioo 0 q then dualBody f hf q z else 0

theorem dualMask_mem : MemLp (dualMask f hf q) 2 volume := by
  let D := tsupport (⇑f) ∪ tsupport (deriv (deriv (⇑f)))
  have hd : IsCompact D := f.hasCompactSupport.union f.hasCompactSupport.deriv.deriv
  have hb : Continuous (dualBody f hf q) :=
    (f.continuous.comp continuous_snd).sub
      (continuous_const.mul ((continuous_const.sub continuous_fst).mul
        ((SHEClosed.Actual.second f hf).continuous.comp continuous_snd)))
  have hm : Measurable (dualMask f hf q) :=
    Measurable.ite (measurable_fst measurableSet_Ioo) hb.measurable measurable_const
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have he : (fun z => ‖dualMask f hf q z‖^2) =
      (Ioo 0 q ×ˢ D).indicator (fun z => ‖dualBody f hf q z‖^2) := by
    funext z
    by_cases ht : z.1 ∈ Ioo 0 q
    · by_cases hx : z.2 ∈ D
      · simp [indicator,dualMask,ht,hx]
      have h0 : f z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun a => hx (Or.inl a))
      have h1 : SHEClosed.Actual.second f hf z.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (f:=deriv (deriv (⇑f))) (fun a => hx (Or.inr a))
      simp [indicator,dualMask,dualBody,ht,hx,h0,h1]
    simp [indicator,dualMask,ht]
  rw [he,integrable_indicator_iff (measurableSet_Ioo.prod hd.measurableSet)]
  exact ((hb.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod hd)).mono_set
    (prod_mono Ioo_subset_Icc_self subset_rfl)

def dualTest : Conv.Space := (dualMask_mem f hf q).toLp _

theorem dualTest_ae : ⇑(dualTest f hf q) =ᵐ[volume] dualMask f hf q :=
  (dualMask_mem f hf q).coeFn_toLp

def dualHeat (l y s : ℝ) : ℝ :=
  Mild.heat f.toBoundedContinuousFunction (s-l) y -
    (1/2:ℝ) * ((q-s) * Mild.heat (SHEClosed.Actual.second f hf) (s-l) y)

theorem dualHeat_integral (l y : ℝ) :
    (∫ s in Ioo l q, dualHeat f hf q l y s) = max (q-l) 0 * f y := by
  rcases le_total l q with h|h
  · have hc (g : ℝ →ᵇ ℝ) : Continuous (fun s => Mild.heat g (s-l) y) :=
      (heat_cont g).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hv : Continuous (dualHeat f hf q l y) :=
      (hc _).sub (continuous_const.mul ((continuous_const.sub continuous_id').mul (hc _)))
    let H := fun s => (s-q) * Mild.heat f.toBoundedContinuousFunction (s-l) y
    have hH : Continuous H := (continuous_id'.sub continuous_const).mul (hc _)
    have hd (s : ℝ) (hs : s ∈ Ioo l q) : HasDerivAt H (dualHeat f hf q l y s) s := by
      have h1 := (heat_deriv hf (sub_pos.mpr hs.1) y).comp s ((hasDerivAt_id' s).sub_const l)
      convert ((hasDerivAt_id' s).sub_const q).mul h1 using 1
      · rfl
      simp only [Function.comp_def,dualHeat]
      ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hH.continuousOn hd
      (hv.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le h] at he
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,he,max_eq_left (sub_nonneg.mpr h)]
    simp only [H,sub_self,zero_mul,heat_zero]
    change (0:ℝ) - (l-q)*f y = _
    ring
  rw [Ioo_eq_empty_of_le h,setIntegral_empty,max_eq_right (sub_nonpos.mpr h),zero_mul]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.dualBody
#print axioms SHEUnified.Group19.Triangle.dualBody
#check @SHEUnified.Group19.Triangle.dualMask
#print axioms SHEUnified.Group19.Triangle.dualMask
#check @SHEUnified.Group19.Triangle.dualMask_mem
#print axioms SHEUnified.Group19.Triangle.dualMask_mem
#check @SHEUnified.Group19.Triangle.dualTest
#print axioms SHEUnified.Group19.Triangle.dualTest
#check @SHEUnified.Group19.Triangle.dualTest_ae
#print axioms SHEUnified.Group19.Triangle.dualTest_ae
#check @SHEUnified.Group19.Triangle.dualHeat
#print axioms SHEUnified.Group19.Triangle.dualHeat
#check @SHEUnified.Group19.Triangle.dualHeat_integral
#print axioms SHEUnified.Group19.Triangle.dualHeat_integral

