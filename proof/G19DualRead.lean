import G19DualAtom
import G19DRamp
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.Limit
open SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Triangle
set_option maxHeartbeats 600000
variable (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (q : ℝ)

open SHEClosed.Actual.PathSpace

theorem dual_projection (Y : Conv.Space) :
    inner ℝ (dualTest f hf q) Y =
    ∫ s in Ioc 0 q, ∫ x, dualBody f hf q (s,x) * Y (s,x) := by
  have he : (fun z => inner ℝ (dualTest f hf q z) (Y z)) =ᵐ[volume]
      fun z => dualMask f hf q z * Y z := by
    filter_upwards [dualTest_ae f hf q] with p hp
    rw [Real.inner_apply,hp,mul_comm]
  rw [L2.inner_def,integral_congr_ae he]
  let y : ℝ × ℝ → ℝ := ⇑Y
  have hi : Integrable (fun z => dualMask f hf q z * y z) volume :=
    (dualMask_mem f hf q).integrable_mul (Lp.memLp Y)
  change (∫ z, dualMask f hf q z * y z) = ∫ s in Ioc 0 q, ∫ x, dualBody f hf q (s,x) * y (s,x)
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi,← setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  by_cases hs : s ∈ Ioo 0 q <;> simp [dualMask,hs]

theorem dual_slice (e : Space) (hq : 0 ≤ q) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 q),
      (∫ x, dualBody f hf q (s,x) * (read e s.toNNReal x : ℝ)) =
        pairing read f.toBoundedContinuousFunction e s -
        (1/2:ℝ) * ((q-s) * pairing read (SHEClosed.Actual.second f hf) e s) := by
  have hi := coords.toL1Read.integrable e q hq
  filter_upwards [hi.prod_right_ae] with s hs
  have intg (g : ℝ →ᵇ ℝ) : Integrable (fun x => (read e s.toNNReal x : ℝ) * g x) volume :=
    hs.mul_bdd g.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => g.norm_coe_le_norm x)
  let g := SHEClosed.Actual.second f hf
  rw [pairing,pairing,← integral_const_mul,← integral_const_mul,
    ← integral_sub (intg _) (((intg g).const_mul (q-s)).const_mul (1/2))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (f x - (1/2:ℝ) * ((q-s)*g x)) * (read e s.toNNReal x : ℝ) =
    (read e s.toNNReal x : ℝ)*f x - (1/2:ℝ)*((q-s)*((read e s.toNNReal x : ℝ)*g x))
  ring

theorem dual_read (e : Space) (Y : Conv.Space) (hq : 0 ≤ q)
    (he : ∀ᵐ s ∂volume.restrict (Ioc 0 q),
      ∀ᵐ x ∂volume, (read e s.toNNReal x : ℝ) = Y (s,x)) :
    (∫ s in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
      (pairing read (SHEClosed.Actual.second f hf)) e s) =
      inner ℝ (dualTest f hf q) Y := by
  let g := SHEClosed.Actual.second f hf
  have h := coords.toL1Read
  have hw : IntegrableOn (fun s => (q-s)*pairing read g e s) (Ioc 0 q) :=
    (pair_int h hq g e).bdd_mul (c:=q) (continuous_const.sub continuous_id').aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs => by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact sub_le_self _ hs.1.le)
  rw [dual_projection,intervalIntegral.integral_of_le hq]
  simp only [driftResidual]
  rw [integral_sub (pair_int h hq f.toBoundedContinuousFunction e)
    (Integrable.const_mul (primitive_int h hq g e).1 _),integral_const_mul,(primitive_int h hq g e).2,
    ← integral_const_mul,← integral_sub (pair_int h hq f.toBoundedContinuousFunction e)
      (Integrable.const_mul hw _)]
  apply integral_congr_ae
  filter_upwards [dual_slice f hf q e hq,he] with s hs he'
  refine hs.symm.trans (integral_congr_ae ?_)
  filter_upwards [he'] with x hx
  exact congrArg (dualBody f hf q (s,x) * ·) hx

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.dual_projection
#print axioms SHEUnified.Group19.Triangle.dual_projection
#check @SHEUnified.Group19.Triangle.dual_slice
#print axioms SHEUnified.Group19.Triangle.dual_slice
#check @SHEUnified.Group19.Triangle.dual_read
#print axioms SHEUnified.Group19.Triangle.dual_read

