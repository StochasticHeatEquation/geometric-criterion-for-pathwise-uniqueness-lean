import L16R5.DF5R3Slab

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
set_option maxHeartbeats 1800000

abbrev rectM (a b c d : ℝ) :=
  (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))

abbrev reg4 (f : ℝ × ℝ → ℝ) := Measurable f ∧ ∀ p, f p ∈ Icc (0:ℝ) 1

theorem rect_int {f : ℝ × ℝ → ℝ} (hf : reg4 f) (a b c d : ℝ) :
    Integrable f (rectM a b c d) :=
  (integrable_const (1:ℝ)).mono' hf.1.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_of_nonneg (hf.2 p).1).trans_le (hf.2 p).2)

theorem slab_rect (n : ℕ) :
    slab.restrict (compactBand n) = rectM 0 1 (-(n:ℝ)) (n:ℝ) := by
  have he : compactBand n = (univ : Set ℝ) ×ˢ Icc (-(n:ℝ)) n := by
    ext p
    simp only [compactBand,mem_ofPred_eq,mem_prod,mem_univ,true_and,mem_Icc,abs_le]
  rw [he,slab,slabTime,← Measure.prod_restrict,Measure.restrict_univ]

theorem affine_Icc (f : ℝ → ℝ) {a b k : ℝ} (hab : a ≤ b) (hk : 0 < k) (z : ℝ) :
    (∫ t in Icc a b, f (z+k*t)) =
      k⁻¹ * ∫ t in Icc (z+k*a) (z+k*b), f t := by
  have hl : z+k*a ≤ z+k*b := by gcongr
  simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hl,
    Measure.restrict_congr_set Ioc_ae_eq_Icc,smul_eq_mul] using
    (intervalIntegral.integral_comp_add_mul (a:=a) (b:=b) f hk.ne' z)

theorem affine_rect {f : ℝ × ℝ → ℝ} (hf : reg4 f)
    {a b c d k l : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hk : 0 < k) (hl : 0 < l)
    (z x : ℝ) :
    (∫ p, f (z+k*p.1,x+l*p.2) ∂rectM a b c d) =
      k⁻¹ * l⁻¹ * ∫ p, f p ∂rectM (z+k*a) (z+k*b) (x+l*c) (x+l*d) := by
  let g := fun p : ℝ × ℝ => f (z+k*p.1,x+l*p.2)
  have hg : reg4 g := ⟨hf.1.comp (by fun_prop : Measurable
    (fun p : ℝ × ℝ => (z+k*p.1,x+l*p.2))),fun p => hf.2 _⟩
  rw [integral_prod _ (rect_int hg a b c d),integral_prod _ (rect_int hf _ _ _ _)]
  simp only [g]
  have he (t : ℝ) := affine_Icc (fun y => f (z+k*t,y)) hcd hl x
  simp_rw [he]
  rw [integral_const_mul,affine_Icc (fun t => ∫ y in Icc (x+l*c) (x+l*d), f (t,y)) hab hk z]
  ring

theorem mono_rect {f : ℝ × ℝ → ℝ} (hf : reg4 f)
    {a b c d e g l r : ℝ}
    (la : e ≤ a) (ub : b ≤ g) (lc : l ≤ c) (ud : d ≤ r) :
    (∫ p, f p ∂rectM a b c d) ≤ ∫ p, f p ∂rectM e g l r := by
  have hi := rect_int hf e g l r
  unfold rectM at *
  rw [Measure.prod_restrict] at hi
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact setIntegral_mono_set hi (ae_of_all _ fun p => (hf.2 p).1)
    (ae_of_all _ fun _ h => ⟨Icc_subset_Icc la ub h.1,Icc_subset_Icc lc ud h.2⟩)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.rect_int
#print axioms CriticalGeometry.DF5.rect_int
#check @CriticalGeometry.DF5.slab_rect
#print axioms CriticalGeometry.DF5.slab_rect
#check @CriticalGeometry.DF5.affine_Icc
#print axioms CriticalGeometry.DF5.affine_Icc
#check @CriticalGeometry.DF5.affine_rect
#print axioms CriticalGeometry.DF5.affine_rect
#check @CriticalGeometry.DF5.mono_rect
#print axioms CriticalGeometry.DF5.mono_rect
