import Unified.Local16.HeatTransport
import Unified.ConvPair
import Unified.Duhamel

open MeasureTheory Filter Set Topology SheTheorem Unified.Conv
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Local16.Volterra

variable {T : ℝ≥0} {k : ℝ}

theorem exp_time (k s t : ℝ) (hst : s ≤ t) :
    k * (∫ r in Ioo s t, Real.exp (-k*r)) = Real.exp (-k*s) - Real.exp (-k*t) := by
  have he (r : ℝ) : Real.exp (-k*r) = Real.exp (-k*(r-s)) * Real.exp (-k*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  conv_lhs => arg 2; enter [2,r]; rw [he]
  rw [integral_mul_const,← mul_assoc,Absorption.exp_weight_integral _ hst,sub_mul,one_mul,← he t]

def pulse (T s : ℝ≥0) (y : ℝ) (p : Plane) :=
  if (s:ℝ) < p.1 ∧ p.1 < (T:ℝ) then heatKernel (p.1-s) (y-p.2) else 0

theorem compose_slice (T s : ℝ≥0) (y k : ℝ) (p : Plane) (r : ℝ) :
    (∫ z, kernel T p (r,z) * (factor k (r,z) * pulse T s y (r,z))) =
      (Ioo (s:ℝ) p.1).indicator (fun t => Real.exp (-k*t) * pulse T s y p) r := by
  by_cases h : (s:ℝ) < r ∧ r < p.1 ∧ p.1 < (T:ℝ)
  · have hr := s.val_nonneg.trans_lt h.1
    rw [indicator_of_mem (show r ∈ Ioo (s:ℝ) p.1 from ⟨h.1,h.2.1⟩)]
    simp only [kernel,convolutionKernel,ite_eq_left h.2.2,ite_eq_left (And.intro hr h.2.1),
      factor,max_eq_right hr.le,pulse,ite_eq_left (And.intro h.1 (h.2.1.trans h.2.2)),
      ite_eq_left (And.intro (h.1.trans h.2.1) h.2.2)]
    have he (z : ℝ) : heatKernel (r-s) (y-z) = heatKernel (r-s) (z-y) := by
      rw [← neg_sub z y,heatKernel_neg]
    simp_rw [he,mul_left_comm (heatKernel (p.1-r) (p.2-_)) (Real.exp _)]
    rw [integral_const_mul,integral_heatKernel_mul_heatKernel (sub_pos.mpr h.2.1)
      (sub_pos.mpr h.1),show p.1-r+(r-s) = p.1-s by ring,← neg_sub y p.2,heatKernel_neg]
  · have hz (z : ℝ) : kernel T p (r,z) * (factor k (r,z) * pulse T s y (r,z)) = 0 := by
      unfold kernel convolutionKernel pulse
      split_ifs with hp hr hs
      · exact (h ⟨hs.1,hr.2,hp⟩).elim
      all_goals simp
    simp_rw [hz,integral_zero]
    by_cases hr : r ∈ Ioo (s:ℝ) p.1
    · rw [indicator_of_mem hr,pulse,ite_eq_right (fun hp => h ⟨hr.1,hr.2,hp.2⟩),mul_zero]
    · rw [indicator_of_notMem hr]

theorem op_discount_atom (hk : 0 ≤ k) (T s : ℝ≥0) (y : ℝ) (p : Plane) :
    k * act T (discount hk (atom T s y)) p =
      (Real.exp (-k*s) - factor k p) * pulse T s y p := by
  have he : (fun q => kernel T p q * discount hk (atom T s y) q) =ᵐ[volume]
      fun q => kernel T p q * (factor k q * pulse T s y q) := by
    filter_upwards [discount_ae hk (atom T s y),atom_ae T s y] with q hq ha
    rw [hq,ha]; rfl
  have hi := (integrable_kernel T p _).congr he
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  rw [act,integral_congr_ae he,Measure.volume_eq_prod ℝ ℝ,integral_prod _ hi]
  simp_rw [compose_slice]
  rw [integral_indicator measurableSet_Ioo,integral_mul_const,← mul_assoc]
  by_cases hp : (s:ℝ) < p.1
  · rw [exp_time _ _ _ hp.le,factor,max_eq_right (s.val_nonneg.trans hp.le)]
  · simp [pulse,hp]

theorem transport_atom (hT : (T:ℝ) ≤ 1) (hk : 0 ≤ k) (s : ℝ≥0) (y : ℝ) :
    transport hT hk (atom T s y) = Real.exp (-k*s) • atom T s y := by
  let g := atom T s y
  let f := discount hk g
  apply Lp.ext
  change ⇑(f + k • op hT f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add f (k • op hT f),Lp.coeFn_smul k (op hT f),
    op_ae hT f,discount_ae hk g,Lp.coeFn_smul (Real.exp (-k*s)) g,atom_ae T s y] with p ha hb hc hd he hf
  change g p = pulse T s y p at hf
  change f p = factor k p * g p at hd
  change _ = (Real.exp (-k*s) • g : Space) p
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc,hd,he,Pi.smul_apply,smul_eq_mul,hf]
  rw [show k * act T f p = _ from op_discount_atom hk T s y p]
  ring

theorem transport_init (hT : (T:ℝ) ≤ 1) (hk : 0 ≤ k) (μ : FiniteMeasure ℝ) :
    transport hT hk (init T μ) = init T μ := by
  rw [init,← (transport hT hk).integral_comp_comm (atom_integrable T 0 μ)]
  simp [transport_atom]

end Unified.Local16.Volterra
