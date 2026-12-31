import G19DualHeat
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.Limit
open SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Triangle
set_option maxHeartbeats 600000
variable (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (q : ℝ)

open MildKernel

theorem dualKernel (l y s : ℝ) (hs : l < s) :
    (∫ x, dualBody f hf q (s,x) * φ s y l x) = dualHeat f hf q l y s := by
  let g := SHEClosed.Actual.second f hf
  have h0 : Integrable (fun x => φ s y l x * f.toBoundedContinuousFunction x) volume :=
    ((smooth s y l).continuous.mul f.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_left
  have h1 : Integrable (fun x => φ s y l x * g x) volume :=
    ((smooth s y l).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (show HasCompactSupport (⇑g) from f.hasCompactSupport.deriv.deriv).mul_left
  rw [dualHeat,← kernel_test _ hs,← kernel_test _ hs,← integral_const_mul,
    ← integral_const_mul,← integral_sub h0 ((h1.const_mul (q-s)).const_mul (1/2))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (f x - (1/2:ℝ) * ((q-s) * g x)) * φ s y l x =
    φ s y l x * f x - (1/2:ℝ)*((q-s)*(φ s y l x * g x))
  ring

theorem dual_atom (T l : ℝ≥0) (hq : q ≤ T) (y : ℝ) :
    inner ℝ (dualTest f hf q) (Conv.atom T l y) = max (q-(l:ℝ)) 0 * f y := by
  let k := fun p : ℝ × ℝ => if (l:ℝ) < p.1 ∧ p.1 < (T:ℝ)
      then heatKernel (p.1 - l) (y-p.2) else 0
  have he : (fun p => inner ℝ (dualTest f hf q p) (Conv.atom T l y p)) =ᵐ[volume]
      fun p => dualMask f hf q p * k p := by
    filter_upwards [dualTest_ae f hf q,Conv.atom_ae T l y] with p h0 h1
    rw [Real.inner_apply,h0,h1,mul_comm]
  have hi : Integrable (fun p => dualMask f hf q p * k p) volume :=
    ((dualMask_mem f hf q).integrable_mul (Lp.memLp (Conv.atom T l y))).congr
      (EventuallyEq.rfl.mul (Conv.atom_ae T l y))
  rw [L2.inner_def,integral_congr_ae he,← dualHeat_integral f hf q l y]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  by_cases hs : s ∈ Ioo (l:ℝ) q
  · have hs' : s ∈ Ioo 0 q := ⟨lt_of_le_of_lt l.coe_nonneg hs.1,hs.2⟩
    have hs'' : (l:ℝ) < s ∧ s < (T:ℝ) := ⟨hs.1,hs.2.trans_le hq⟩
    simp only [indicator_of_mem hs,k,dualMask,if_pos hs',if_pos hs'']
    exact dualKernel f hf q l y s hs.1
  rw [indicator_of_notMem hs]
  by_cases ha : s ∈ Ioo 0 q
  · have hb : ¬ ((l:ℝ) < s ∧ s < (T:ℝ)) := fun e => hs ⟨e.1,ha.2⟩
    simp [k,hb]
  simp [dualMask,ha]

theorem dual_init (ν : FiniteMeasure ℝ) (T : ℝ≥0) (hp : 0 ≤ q) (hq : q ≤ T) :
    inner ℝ (dualTest f hf q) (Conv.init T ν) = q * ∫ y, f y ∂ν := by
  rw [Conv.init,← integral_inner (Conv.atom_integrable T 0 ν),← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change inner ℝ (dualTest f hf q) (Conv.atom T 0 y) = q * f y
  rw [dual_atom f hf q T 0 hq,NNReal.coe_zero,sub_zero,max_eq_left hp]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.dualKernel
#print axioms SHEUnified.Group19.Triangle.dualKernel
#check @SHEUnified.Group19.Triangle.dual_atom
#print axioms SHEUnified.Group19.Triangle.dual_atom
#check @SHEUnified.Group19.Triangle.dual_init
#print axioms SHEUnified.Group19.Triangle.dual_init

