import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Unified.Theory07.Potential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s m : ℝ} {h : ℝ → ℝ}

theorem potential_decay (hl : 0 < ℓ) (hh : Density h) {l : Filter ℝ}
    [l.IsCountablyGenerated] (ha : Tendsto (fun x => |x|) l atTop) :
    Tendsto (potential ℓ h) l (𝓝 0) := by
  have ht : Tendsto (potential ℓ h) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun x y => kernel ℓ x y * h y) (f := fun _ => 0) _
      (Eventually.of_forall fun x => (kernel_integrable hl hh x).aestronglyMeasurable)
      ?_ hh.integrable.norm ?_
    · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_norm hl x y)
    · refine Eventually.of_forall fun y => ?_
      have hd : Tendsto (fun x => |x-y|) l atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [ha.eventually (eventually_ge_atTop (b + |y|))] with x hx
        have ht' : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
        exact le_of_add_le_add_right (hx.trans ht')
      have hk : Tendsto (fun x => kernel ℓ x y) l (𝓝 0) :=
        tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hl)).mpr hd)
      simpa using hk.mul_const (h y)
  simpa using ht

theorem contact_exists (hl : 0 < ℓ) (hh : Density h) (hp : 0 < m)
    (he : h =ᵐ[volume] profile ℓ s m h) :
    ∃ a, potential ℓ h a = m ∧ ∀ x < a, potential ℓ h x < m := by
  let E := {x | m ≤ potential ℓ h x}
  have ne : E.Nonempty := by
    by_contra hn
    have hz : h =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [he] with x hx
      have lt : potential ℓ h x < m := lt_of_not_ge fun hle => hn ⟨x, hle⟩
      rw [hx, profile, max_eq_right (sub_nonpos.mpr lt.le), zero_div]
    have := hh.mass
    rw [integral_congr_ae hz, integral_zero] at this
    exact zero_ne_one this
  have hd := potential_decay hl hh tendsto_abs_atBot_atTop
  obtain ⟨c,hc⟩ := eventually_atBot.1 (hd.eventually (gt_mem_nhds hp))
  have hb : BddBelow E := by
    refine ⟨c, fun x hx => le_of_not_gt fun hxc => ?_⟩
    exact (hc x hxc.le).not_ge hx
  let a := sInf E
  have ha : m ≤ potential ℓ h a :=
    (isClosed_le continuous_const (potential_continuous hl hh)).csInf_mem ne hb
  have left : ∀ x < a, potential ℓ h x < m :=
    fun x hx => lt_of_not_ge fun hle => hx.not_ge (csInf_le hb (show x ∈ E from hle))
  refine ⟨a, le_antisymm ?_ ha, left⟩
  apply le_of_tendsto ((potential_continuous hl hh).continuousWithinAt (s := Iio a))
  filter_upwards [self_mem_nhdsWithin] with x hx using (left x hx).le

theorem initial_contact (hl : 0 < ℓ) (hh : Density h) (hp : 0 < m)
    (he : h =ᵐ[volume] profile ℓ s m h) :
    ∃ a, potential ℓ h a = m ∧ slope ℓ h a = ℓ*m ∧
      (∀ x < a, potential ℓ h x < m) ∧ (∀ᵐ x ∂volume.restrict (Iic a), h x = 0) := by
  obtain ⟨a, ha, hlt⟩ := contact_exists hl hh hp he
  have hz : ∀ᵐ x ∂volume.restrict (Iic a), h x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic, he.restrict] with x hx hx'
    have hle : potential ℓ h x ≤ m := by
      rcases (show x ≤ a from hx).eq_or_lt with hxa|hxa
      · exact hxa.symm ▸ ha.le
      exact (hlt x hxa).le
    rw [hx', profile, max_eq_right (sub_nonpos.mpr hle), zero_div]
  have hw : weight ℓ h =ᵐ[volume.restrict (Iic a)] (fun _ => 0) := by
    filter_upwards [hz] with x hx
    rw [weight, hx, mul_zero]
  have hL : leftMass ℓ h a = 0 := by
    rw [leftMass, integral_congr_ae hw, integral_zero, mul_zero]
  refine ⟨a, ha, ?_, hlt, hz⟩
  rw [split_potential hl hh] at ha
  simp only [hL, zero_add] at ha
  rw [slope, hL, sub_zero, ha]

/-- A downward matching slope forces the whole right-hand density to vanish. -/
theorem right_empty (hl : 0 < ℓ) (hh : Density h) {a : ℝ}
    (hd : slope ℓ h a = -ℓ * potential ℓ h a) :
    ∀ᵐ x ∂volume.restrict (Ioi a), h x = 0 := by
  have hR : rightMass ℓ h a = 0 := by
    rw [split_potential hl hh, slope] at hd
    apply (mul_eq_zero.mp (show ℓ * rightMass ℓ h a = 0 by linarith)).resolve_left hl.ne'
  rw [rightMass] at hR
  have hi := weight_integrable hh (-ℓ) a measurableSet_Ioi
      (fun _ hy => mul_le_mul_of_nonpos_left (le_of_lt hy) (neg_nonpos.mpr hl.le))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] weight (-ℓ) h := by
    filter_upwards [ae_mono Measure.restrict_le_self hh.nonneg] with x hx
    exact mul_nonneg (exp_pos _).le hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    ((mul_eq_zero.mp hR).resolve_left (exp_pos _).ne')
  filter_upwards [hz] with x hx
  exact (mul_eq_zero.mp (show exp (-ℓ*x) * h x = 0 from hx)).resolve_left (exp_pos _).ne'

theorem mass_between (hl : 0 < ℓ) (hh : Density h) {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ᵐ x ∂volume.restrict (Iic a), h x = 0)
    (hd : slope ℓ h b = -ℓ * potential ℓ h b) :
    (∫ x in a..b, h x) = 1 := by
  have hi (x : ℝ) := integral_add_compl (measurableSet_Iic (a := x)) hh.integrable
  simp only [compl_Iic, hh.mass] at hi
  have ha := hi a
  rw [integral_congr_ae (show h =ᵐ[volume.restrict (Iic a)] (fun _ => 0) from hz),
    integral_zero, zero_add] at ha
  have hr : h =ᵐ[volume.restrict (Ioi b)] (fun _ => 0) := right_empty hl hh hd
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hh.integrable.integrableOn hab,
    ha, integral_congr_ae hr, integral_zero, sub_zero]

theorem above_contact_oscillator {b : ℝ} (hb : 0 < b) (hl : 0 < ℓ)
    (hs : s = 2 / (ℓ * (1+b^2))) (hh : Density h)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h)
    {x : ℝ} (hx : energy ℓ s h ≤ potential ℓ h x) :
    HasDerivAt (slope ℓ h) (-(b*ℓ)^2 *
      (potential ℓ h x - (1 + 1/b^2) * energy ℓ s h)) x := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hd := (maximizer_ode hl hs' hh hm x).2
  rw [max_eq_left (sub_nonneg.mpr hx)] at hd
  convert hd using 1
  rw [hs]
  field_simp
  ring

#print axioms potential_decay
#print axioms contact_exists
#print axioms initial_contact
#print axioms right_empty
#print axioms mass_between
#print axioms above_contact_oscillator
#check above_contact_oscillator
end Unified.Theory07
