import Point6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

def ker (z : ℝ) (b : ℝ → ℝ) (x : ℝ) :=
  x^(1-α.val)*(b (z*(1+x))/(1+x))
theorem shiftT (hz : 0 < z) (b : ℝ → ℝ) :
    Unified.BetaInversion.T0 (α.val-1) b z =
      (∫ x in Ioi (0:ℝ), ker α z b x)/Gamma (2-α.val) := by
  have e : (fun x : ℝ => z*(1+x)) '' (Ioi 0) = Ioi z := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_Ioi.mpr (by nlinarith [mem_Ioi.mp hx])
    intro h
    exact ⟨y/z-1,mem_Ioi.mpr (sub_pos.mpr ((one_lt_div hz).mpr h)),by field_simp;ring⟩
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun v => z*(1+v)) z (Ioi 0) x := by
    intro x _
    simpa using (((hasDerivAt_id' x).const_add 1).const_mul z).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun x : ℝ => z*(1+x)) (Ioi 0) :=
    fun _ _ _ _ h => add_left_cancel (mul_left_cancel₀ hz.ne' h)
  rw [Unified.BetaInversion.T0_substitution hz,← e,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi,
    show 1-(α.val-1)=2-α.val by ring,div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp := mem_Ioi.mp hx
  simp only [ker,smul_eq_mul,abs_of_pos hz,show z*(1+x)-z=z*x by ring,
    Real.mul_rpow hz.le hp.le,neg_sub]
  field_simp
  rw [← Real.rpow_add hz,show (α.val-1)+(1-α.val)=0 by ring,rpow_zero,one_mul]
theorem Kint (hz : 0 < z) (hb : ContDiff ℝ ∞ b) :
    IntegrableOn (ker α z (P.sharp b)) (Ioi 0) := by
  obtain ⟨M,hM,hm⟩ := P.sharpBound hb
  have hi : IntegrableOn (fun x : ℝ => x^(1-α.val)) (Ioo 0 2) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 2)).mpr
      (by linarith [α.property.2])
  have ht := integrableOn_Ioi_rpow_of_lt (show -α.val < -1 by linarith [α.property.1]) (show (0:ℝ)<1 by norm_num)
  have hc : ContinuousOn (ker α z (P.sharp b)) (Ioi 0) := by
    have h := (P.sharp2 hb).continuousOn.comp (f := fun x => z*(1+x))
      (by fun_prop) (s := Ioi (0:ℝ)) (fun x hx => mul_pos hz (show 0 < 1+x by linarith [mem_Ioi.mp hx]))
    exact (continuousOn_id.rpow_const (fun x hx => Or.inl (mem_Ioi.mp hx).ne')).mul
      (h.div (by fun_prop) (fun x hx => by linarith [mem_Ioi.mp hx]))
  have e {x : ℝ} (hx : 0 < x) : ‖ker α z (P.sharp b) x‖ ≤ x^(1-α.val)*M/(1+x) := by
    rw [ker,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.rpow_pos_of_pos hx _),
      abs_of_pos (show 0 < 1+x by positivity),← mul_div_assoc]
    gcongr
    exact hm _ (by positivity)
  have h1 : IntegrableOn (ker α z (P.sharp b)) (Ioo 0 2) := by
    refine (hi.integrable.mul_const M).mono' ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 := hx.1
    exact (e hx0).trans (div_le_self (by positivity) (by linarith))
  have h2 : IntegrableOn (ker α z (P.sharp b)) (Ioi 1) := by
    refine (ht.integrable.mul_const M).mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 := zero_lt_one.trans (mem_Ioi.mp hx)
    refine (e hx0).trans ?_
    rw [show 1-α.val = -α.val+1 by ring,rpow_add hx0,rpow_one,div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ x^(-α.val)*M by positivity]
  exact (h1.union h2).mono_set (fun x hx => by
    by_cases h : x < 2
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr (mem_Ioi.mpr (by linarith)))
#print axioms Kint
#print axioms shiftT
end Gen.Par
