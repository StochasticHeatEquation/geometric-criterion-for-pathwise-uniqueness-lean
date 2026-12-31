import L10A2.L2Weak
import Unified.DampOrder

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

/-- Column mass, retaining the full exponential. The top edge carries no
Lebesgue mass and there is no division by the damping parameter. -/
theorem previous_mass (D : Dom) (hr : 0 ≤ r) {p : Pt} (hp : p.1 ∈ Ioc (0:ℝ) (T:ℝ)) :
    r * (∫ q, k D r q p ∂strip T) ≤ 1 := by
  let w := fun s : ℝ => Real.exp (-r * (p.1-s)) * r
  let J := Ioo (0:ℝ) p.1
  have sub : J ⊆ Ioc (0:ℝ) (T:ℝ) := fun _ hs => ⟨hs.1,hs.2.le.trans hp.2⟩
  have hi : Integrable (J.indicator w) (times T) := by
    apply Integrable.indicator _ measurableSet_Ioo
    exact (Continuous.integrableOn_Icc (by unfold w; fun_prop)).mono_set Ioc_subset_Icc_self
  have he : (∫ s, J.indicator w s ∂times T) ≤ 1 := by
    rw [integral_indicator (show MeasurableSet J from measurableSet_Ioo)]
    unfold times
    rw [Measure.restrict_restrict_of_subset sub]
    have h := Absorption.damp_affine_integral r 1 0 hp.1
    simp only [zero_mul,add_zero,mul_one] at h
    exact h.trans_le (sub_le_self _ (Real.exp_pos _).le)
  have hk := (previous_int D hr T p).1
  rw [integral_prod _ hk,← integral_const_mul]
  apply le_trans _ he
  apply integral_mono_ae (hk.integral_prod_left.const_mul r) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases h : s < p.1
  · rw [indicator_of_mem (show s ∈ J from ⟨hs.1,h⟩)]
    have ih := integrable_heatKernel_sub (sub_pos.mpr h) p.2
    have hz : (∫ y, k D r (s,y) p) ≤ Real.exp (-r * (p.1-s)) := by
      refine (integral_mono (previous_row D hr s p).1
        (ih.const_mul (Real.exp (-r * (p.1-s)))) ?_).trans_eq ?_
      · intro y
        simp only [k,ite_eq_left (And.intro hs.1.le h)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        refine (row_le D _ _).trans_eq ?_
        dsimp only
        rw [← neg_sub p.2 y,heatKernel_neg]
      rw [integral_const_mul,integral_heatKernel_sub (sub_pos.mpr h),mul_one]
    exact (mul_le_mul_of_nonneg_left hz hr).trans_eq (mul_comm _ _)
  rw [indicator_of_notMem (show s ∉ J from fun hh => h hh.2)]
  simp [k,h]

def pushTest (D : Dom) (r : ℝ) (T : ℝ≥0) (f : Pt → ℝ) (p : Pt) :=
  r * back D r T f p

theorem push_mass (D : Dom) (hr : 0 ≤ r) (hf : BTest f) (hi : Integrable f (strip T))
    (hn : ∀ p, 0 ≤ f p) :
    (∫ q, pushTest D r T f q ∂strip T) ≤ ∫ p, f p ∂strip T := by
  have h := back_prod D hr hf.1 hi
  unfold pushTest back
  rw [integral_const_mul,integral_integral_swap (f := fun q p => k D r q p * f p) h,
    ← integral_const_mul]
  apply integral_mono_ae (h.integral_prod_right.const_mul r) hi
  have ht : ∀ᵐ p ∂strip T, p.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_of_le_one_left (hn p) (previous_mass D hr hp)

theorem push_int (D : Dom) (hr : 0 ≤ r) (hf : BTest f) (hi : Integrable f (strip T)) :
    Integrable (pushTest D r T f) (strip T) :=
  (back_integrable D hr hf hi).const_mul r

theorem push_bound (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) {B : ℝ}
    (hb : ∀ p, ‖f p‖ ≤ B) (p : Pt) : ‖pushTest D r T f p‖ ≤ rate r T * B := by
  rw [pushTest,norm_mul,Real.norm_of_nonneg hr]
  exact contract D hr T p hb

theorem push_bt (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) :
    BTest (pushTest D r T f) := by
  obtain ⟨B,hb⟩ := hf.2
  exact ⟨(back_bt D hr T hf).1.const_mul r,_,push_bound D hr T hb⟩

theorem push_nn (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hn : ∀ p, 0 ≤ f p) (p : Pt) :
    0 ≤ pushTest D r T f p := mul_nonneg hr (back_nn D r T hn p)

end Unified.Theory11.BandClosure.A2
end
