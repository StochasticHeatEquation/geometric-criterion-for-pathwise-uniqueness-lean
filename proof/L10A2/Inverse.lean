import L10A2.Back
import Unified.ConvObservation

/-! Only Single is requested from the A1 owner. No potential or solution occurs in Single. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

/-- A1 with one start (s,x) and one strictly later Borel observation.
The exponential in the intermediate kernel is measured from the start. -/
def Single (D : Dom) (r : ℝ) (T : ℝ≥0) : Prop :=
  ∀ S : ℝ≥0, S ≤ T → ∀ φ : ℝ → ℝ, BTest φ →
    ∀ q : Pt, 0 ≤ q.1 → q.1 < (S:ℝ) →
      test D 0 S φ q = test D r S φ q + r * back D r S (test D 0 S φ) q

theorem restrict_strip {S : ℝ≥0} (h : S ≤ T) :
    (strip T).restrict (Prod.fst ⁻¹' Ioc (0:ℝ) (S:ℝ)) = strip S := by
  rw [strip_eq,strip_eq,Conv.spaceTime_eq,Conv.spaceTime_eq,
    Measure.restrict_restrict_of_subset (preimage_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h)))]

theorem time_cut {S : ℝ≥0} (h : S ≤ T) (w : Pt → ℝ)
    (hz : ∀ p, ¬(0 ≤ p.1 ∧ p.1 < (S:ℝ)) → w p = 0) :
    (∫ p, w p ∂strip T) = ∫ p, w p ∂strip S := by
  rw [← restrict_strip h,← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  have ht : ∀ᵐ p ∂strip T, p.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  apply integral_congr_ae
  filter_upwards [ht] with p hp
  by_cases hs : p.1 ≤ (S:ℝ)
  · exact (indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (S:ℝ) from
      ⟨hp.1,hs⟩) w).symm
  rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Ioc (0:ℝ) (S:ℝ) from fun h' => hs h'.2)]
  exact hz p (fun h' => hs h'.2.le)

theorem single_all (a : Single D r T) {S : ℝ≥0} (hS : S ≤ T) (hf : BTest φ) (q : Pt) :
    test D 0 S φ q = test D r S φ q + r * back D r T (test D 0 S φ) q := by
  by_cases h : 0 ≤ q.1 ∧ q.1 < (S:ℝ)
  · rw [a S hS φ hf q h.1 h.2]
    have he : back D r T (test D 0 S φ) q = back D r S (test D 0 S φ) q := by
      apply time_cut hS
      intro p hp
      rw [test_zero D 0 hp, mul_zero]
    rw [he]
  have he : back D r T (test D 0 S φ) q = 0 := by
    have hz (p : Pt) : k D r q p * test D 0 S φ p = 0 := by
      by_cases hp : 0 ≤ p.1 ∧ p.1 < (S:ℝ)
      · have hq : ¬(0 ≤ q.1 ∧ q.1 < p.1) := fun b => h ⟨b.1,b.2.trans hp.2⟩
        rw [k,ite_eq_right hq,zero_mul]
      rw [test_zero D 0 hp,mul_zero]
    simp only [back,hz,integral_zero]
  rw [test_zero D 0 h,test_zero D r h,he,mul_zero,add_zero]

def across (D : Dom) (f : Pt → ℝ) (p : Pt) (t : ℝ) :=
  test D 0 t (fun y => f (t,y)) p

theorem triangle_int (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) (q : Pt) :
    Integrable (fun z : Pt × ℝ => k D r q z.1 * across D f z.1 z.2)
      ((strip T).prod (times T)) := by
  obtain ⟨B,hb⟩ := hf.2
  exact ((k_int D hr T q).comp_fst (times T)).mul_bdd (c := B)
    (test_meas D 0 hf.1).aestronglyMeasurable (ae_of_all _ fun z =>
      test_bound D le_rfl z.2 z.1 (cut_bt hf z.2).1 fun y => hb (z.2,y))

theorem triangle_swap (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) (q : Pt) :
    back D r T (back D 0 T f) q =
      ∫ t, back D r T (fun p => across D f p t) q ∂times T := by
  unfold back
  rw [← integral_integral_swap (f := fun p t => k D r q p * across D f p t)
    (triangle_int D hr T hf q)]
  apply integral_congr_ae
  filter_upwards with p
  rw [integral_const_mul]
  exact congrArg (k D r q p * ·) (back_time D le_rfl T hf p)

/-- This step includes the entire triangle, for signed space-time tests. -/
theorem single_back (a : Single D r T) (hr : 0 ≤ r) (hf : BTest f) (q : Pt) :
    back D 0 T f q = back D r T f q + r * back D r T (back D 0 T f) q := by
  rw [triangle_swap D hr T hf q, back_time D le_rfl T hf q, back_time D hr T hf q,
    ← integral_const_mul]
  have hi : Integrable (fun t => back D r T (fun p => across D f p t) q) (times T) :=
    (triangle_int D hr T hf q).integral_prod_right
  have hj : Integrable (fun t => test D r t (fun y => f (t,y)) q) (times T) :=
    (bmul (k_int D hr T q) hf).integral_prod_left
  rw [← integral_add hj (hi.const_mul r)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact single_all a (S := ⟨t,ht.1.le⟩) (NNReal.coe_le_coe.mp ht.2) (cut_bt hf t) q

/-- Reverse the placement of the damping. This works both for terminal
tests and for integrals of tests. No second semigroup assumption is used. -/
theorem interchange (a : Single D r T) (hr : 0 ≤ r) (hf : BTest f) (hg : BTest g)
    (he : ∀ q, f q = g q + r * back D r T f q) :
    ∀ q, f q = g q + r * back D 0 T g q := by
  let z := fun p => g p + r * back D 0 T g p
  have hz := comb hg (back_bt D le_rfl T hg) r
  have hz' : BTest z := hz
  let e := fun p => f p + (-1:ℝ) * z p
  have hzero : e = 0 := by
    apply strict_unique D hr T (comb hf hz' (-1))
    intro q
    have hb : back D r T e q = back D r T f q + (-1:ℝ) * back D r T z q :=
      congrFun (back_comb D hr T hf hz' (-1)) q
    have hc : back D r T z q = back D r T g q + r * back D r T (back D 0 T g) q :=
      congrFun (back_comb D hr T hg (back_bt D le_rfl T hg) r) q
    rw [hb,hc]
    change f q + (-1:ℝ) * (g q + r * back D 0 T g q) - _ = 0
    rw [he q,single_back a hr hg q]
    ring
  intro q
  have h : f q + (-1:ℝ) * (g q + r * back D 0 T g q) = 0 := congrFun hzero q
  linarith

theorem test_reverse (a : Single D r T) (hr : 0 ≤ r) {S : ℝ≥0}
    (hS : S ≤ T) (hf : BTest φ) (q : Pt) :
    test D 0 S φ q = test D r S φ q + r * back D 0 T (test D r S φ) q :=
  interchange a hr (test_bt D le_rfl S hf) (test_bt D hr S hf) (single_all a hS hf) q

theorem back_reverse (a : Single D r T) (hr : 0 ≤ r) (hf : BTest f) (q : Pt) :
    back D 0 T f q = back D r T f q + r * back D 0 T (back D r T f) q :=
  interchange a hr (back_bt D le_rfl T hf) (back_bt D hr T hf) (single_back a hr hf) q

end Unified.Theory11.BandClosure.A2
end
