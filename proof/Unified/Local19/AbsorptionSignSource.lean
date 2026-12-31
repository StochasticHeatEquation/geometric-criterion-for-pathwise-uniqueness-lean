import Unified.Local19.AbsorptionSignCore
noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology NNReal ENNReal
namespace Unified.Local19.AbsorptionSign
variable {δ s t h : ℝ} {a : Source}



abbrev T := Ioc (0 : ℝ) 1
abbrev slab : Measure Plane := (volume.restrict T).prod volume
def convolution (δ : ℝ) (a : Source) (t : ℝ) := recent δ a 0 t

theorem extend (i : Integrable a slab) :
    ∃ b : Source, Measurable b ∧ Integrable b ∧
      (∀ p : Plane, p.1 ≤ 0 → b p = 0) ∧ b =ᵐ[slab] a := by
  let S := T ×ˢ (univ : Set ℝ)
  have m : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have e : slab = volume.restrict S := Measure.restrict_prod_eq_prod_univ _
  let c := i.aestronglyMeasurable.mk a
  have eq : a =ᵐ[slab] c := i.aestronglyMeasurable.ae_eq_mk
  have j := i.congr eq
  rw [e] at j
  refine ⟨S.indicator c, i.aestronglyMeasurable.measurable_mk.indicator m,
    (integrable_indicator_iff m).mpr j,fun p hp => indicator_of_notMem
      (fun h : p ∈ S => hp.not_gt h.1.1) _, ?_⟩
  refine EventuallyEq.trans ?_ eq.symm
  rw [e]
  filter_upwards [ae_restrict_mem m] with p hp
  exact indicator_of_mem hp _

theorem mat_congr {b : Source} (e : b =ᵐ[slab] a) (δ t : ℝ) :
    ∀ᵐ v ∂volume.restrict T, ∀ x, mat δ b t (v,x) = mat δ a t (v,x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod e] with v ev
  intro x
  apply integral_congr_ae
  filter_upwards [ev] with y ey
  exact congrArg (heatKernel (δ*(t-v)) (x-y) * ·) ey

theorem eq_flow {b : Source} (hd : 0 < δ) (z : ∀ p : Plane, p.1 ≤ 0 → b p = 0)
    (e : b =ᵐ[slab] a) (ht : t ∈ T) (x : ℝ) :
    flow δ b t x = convolution δ a t x := by
  unfold flow convolution recent
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 t)
    (f := fun v => mat δ b t (v,x)) (by
      intro v hv
      rcases le_or_gt v 0 with h|h
      · simp [mat,K,row,show ∀ y, b (v,y) = 0 from fun y => z (v,y) h]
      exact mat_zero hd (le_of_not_ge fun l => hv ⟨h,l⟩) x)]
  apply integral_congr_ae
  exact (mat_congr e δ t).filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)) |>.mono fun _ u => u x

def pairing (δ : ℝ) (a : Source) (p : Plane) :=
  sgn (convolution δ a p.1 p.2) * a p

end Unified.Local19.AbsorptionSign
namespace Unified.Local19
open AbsorptionSign

/-- The time measure is Lebesgue on (0,1], equal to that on (0,1).
No representative or boundedness of the source is required. -/
theorem heat_convolution_sign {δ : ℝ} {a : Source} (hd : 0 < δ) (i : Integrable a slab) :
    Integrable (convolution δ a 1) ∧ Integrable (pairing δ a) slab ∧
    N (convolution δ a 1) ≤ ∫ p, pairing δ a p ∂slab := by
  obtain ⟨b,mb,ib,z,e⟩ := extend i
  have h1 : flow δ b 1 = convolution δ a 1 := funext (eq_flow hd z e ⟨zero_lt_one,le_rfl⟩)
  have j : Integrable (pair δ b) slab := by
    rw [slab,Measure.restrict_prod_eq_prod_univ]
    exact (pair_int mb ib δ).integrableOn
  have eq : pair δ b =ᵐ[slab] pairing δ a := by
    filter_upwards [e,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
      (show MeasurableSet T from measurableSet_Ioc))] with p ep hp
    rw [pair,pairing,eq_flow hd z e hp,ep]
  refine ⟨h1 ▸ (flow_bound hd mb ib 1).1,j.congr eq,?_⟩
  rw [← h1,← integral_congr_ae eq,integral_prod _ j]
  exact raw_sign hd mb ib z

end Unified.Local19

namespace Unified.Local19.AbsorptionSign
variable {δ t : ℝ} {a b : Source}

theorem time_int (hd : 0 < δ) (i : Integrable a slab) (ht : t ∈ T) :
    ∀ᵐ x ∂volume, IntegrableOn (fun v => mat δ a t (v,x)) (Ioc 0 t) := by
  obtain ⟨c,mc,ic,_,e⟩ := extend i
  filter_upwards [(mat_set_int hd mc ic t (Ioc 0 t)).prod_left_ae] with x ix
  exact ix.congr ((mat_congr e δ t).filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)) |>.mono fun _ u => u x)

theorem K_int {f : ℝ → ℝ} (i : Integrable f) (s x : ℝ) :
    Integrable (fun y => heatKernel s (x-y)*f y) := by
  rcases lt_or_ge 0 s with h|h
  · refine (i.norm.const_mul (heatKernel s 0)).mono'
      ((mkern measurable_const (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        i.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero h _) (norm_nonneg _)
  · simp [heatKernel,not_lt.mpr h]

theorem convolution_sub (hd : 0 < δ) (ia : Integrable a slab) (ib : Integrable b slab)
    (ht : t ∈ T) : ∀ᵐ x ∂volume, convolution δ (a-b) t x =
      convolution δ a t x - convolution δ b t x := by
  filter_upwards [time_int hd ia ht,time_int hd ib ht] with x u v
  unfold convolution recent
  rw [← integral_sub u v]
  apply integral_congr_ae
  have l : volume.restrict (Ioc 0 t) ≤ volume.restrict T := Measure.restrict_mono (μ:=volume) (Ioc_subset_Ioc_right ht.2) le_rfl
  filter_upwards [ae_mono l ia.prod_right_ae,ae_mono l ib.prod_right_ae] with r ir jr
  unfold mat K row
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub (K_int (f:=row a r) ir _ _) (K_int (f:=row b r) jr _ _)

end Unified.Local19.AbsorptionSign
