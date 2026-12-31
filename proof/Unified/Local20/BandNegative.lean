import Unified.Local20.BandPair

/-! A sample-wise estimate by a single compensated scalar integral.
Only spacetime almost-everywhere bounds are imposed on the multiplier. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

def fee (c : ℝ) (g : Field) (y : Plane) := mass c y * max (-g y) 0

theorem fee_meas (c : ℝ) {g : Field} (hg : Measurable g) : Measurable (fee c g) :=
  (mass_meas c).mul (hg.neg.max measurable_const)

theorem fee_le {c : ℝ} (hc : 0 ≤ c) (g : Field) (y : Plane) : ‖fee c g y‖ ≤ ‖g y‖ := by
  have h := mass_bounds hc y
  rw [fee,Real.norm_of_nonneg (mul_nonneg h.1 (le_max_right _ _)),Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (le_max_right _ _) h.2.le).trans
    (max_le (neg_le_abs _) (abs_nonneg _))

theorem fee_int {c : ℝ} (hc : 0 ≤ c) {g : Field} (hg : Measurable g)
    (hi : Integrable g slab) : Integrable (fee c g) slab :=
  hi.mono (fee_meas c hg).aestronglyMeasurable (ae_of_all _ (fee_le hc g))

theorem strict_loss {c r b u j d : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hB : r*b ≤ c) (hj : 0 ≤ j) (hd : c*j ≤ d) (hd' : d < 1) :
    let v := (if u < 0 then (1:ℝ) else 0) - c*j
    let L := c * (u*v + r*(b*u*j)) + r*(d * max (-(b*u)) 0)
    L ≤ 0 ∧ (L = 0 → 0 ≤ u) := by
  dsimp only
  by_cases hu : u < 0
  · rw [ite_eq_left hu,max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb hu.le))]
    have h : 0 < c*(1-d) + (c-r*b)*(d-c*j) :=
      add_pos_of_pos_of_nonneg (mul_pos hc (sub_pos.mpr hd'))
        (mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hd))
    have e : c * (u*(1-c*j) + r*(b*u*j)) + r*(d * -(b*u)) =
        u * (c*(1-d) + (c-r*b)*(d-c*j)) := by ring
    rw [e]
    exact ⟨(mul_neg_of_neg_of_pos hu h).le,fun h0 =>
      ((mul_neg_of_neg_of_pos hu h).ne h0).elim⟩
  · have h := not_lt.mp hu
    rw [ite_eq_right hu,max_eq_right (neg_nonpos.mpr (mul_nonneg hb h))]
    refine ⟨?_,fun _ => h⟩
    have hn := mul_nonneg (mul_nonneg hc.le h) (mul_nonneg (sub_nonneg.mpr hB) hj)
    linarith only [hn]

theorem fee_mark {c : ℝ} (hc : 0 ≤ c) (g : Field) (k : ℕ) (p : Point)
    {j : ℝ} (hj : 0 ≤ j) (hd : c*j ≤ mass c (xy p)) :
    -(lift k (fee c g) p) ≤ c * (lift k g p * j) := by
  simp only [lift,smul_eq_mul,fee]
  split
  · have h := mark_nonneg k p.2.2
    have ha := mul_le_mul_of_nonneg_left (le_max_left (-g (xy p)) 0)
      (mul_nonneg hc hj)
    have hb := mul_le_mul_of_nonneg_right hd (le_max_right (-g (xy p)) 0)
    have hh := mul_le_mul_of_nonneg_left (ha.trans hb) h
    linarith only [hh]
  · simp

variable {N : Measure Point} [SigmaFinite N] {u b : Field} {r c : ℝ} {k : ℕ}

theorem sample {ξ : FiniteMeasure ℝ} (hc : 0 < c)
    (hb : ∀ᵐ y ∂slab, 0 ≤ b y ∧ r*b y ≤ c) (hu : Measurable u)
    (hg : Measurable (b*u)) (hi : Integrable (b*u) slab)
    (hn : Integrable (lift k (b*u)) N) (hm : Integrable (lift k (fee c (b*u))) N)
    (he : (Conv.init 1 ξ + (mix N xy (lift k (b*u)) - r • mix slab id (b*u)) :
      Conv.Space) =ᵐ[slab] u) :
    let I := (∫ p, lift k (fee c (b*u)) p ∂N) - r * ∫ y, fee c (b*u) y ∂slab
    0 ≤ I ∧ (I = 0 → ∀ᵐ y ∂slab, 0 ≤ u y) := by
  let f := fun y => if u y < 0 then (1:ℝ) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt hu measurable_const)
    measurable_const measurable_const
  have hf' (y) : f y ∈ Icc (0:ℝ) 1 := by unfold f; split <;> simp
  let v := fun y => f y - c * J c f y
  have hj := test_bounds hc.le hf hf'
  have hv : Measurable v := hf.sub (measurable_const.mul (J_meas c hf))
  have hv' (y) : ‖v y‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    unfold v
    have hz := mul_nonneg hc.le (hj y).1
    constructor <;> linarith [(hj y).2,(mass_bounds hc.le y).2,(hf' y).1,(hf' y).2]
  obtain ⟨hU,eq⟩ := pair_equation hg hi hn he hv hv'
  have hj' (y) : ‖J c f y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hj y).1]
    have hi' := (K_int c y).mul_bdd (c := 1) hf.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hf' z).1).trans_le (hf' z).2)
    exact (integral_mono hi' (K_int c y)
      (fun z => mul_le_of_le_one_right (K_nn _ _ _) (hf' z).2)).trans (K_le hc.le _)
  have hr : J 0 v = J c f := funext (resolvent hc.le hf hf')
  rw [hr] at eq
  have hN : Integrable (fun z => lift k (b*u) z * J c f (xy z)) N :=
    hn.mul_bdd ((J_meas c hf).comp xy_meas).aestronglyMeasurable
      (ae_of_all _ fun z => hj' (xy z))
  have hA := integral_mono hm.neg (hN.const_mul c)
    (show ∀ z, -(lift k (fee c (b*u)) z) ≤ c * (lift k (b*u) z * J c f (xy z))
      from fun z => fee_mark hc.le _ _ _ (hj _).1 (hj _).2)
  simp only [Pi.neg_apply,integral_neg,integral_const_mul] at hA
  have h0 : 0 ≤ ∫ z, J c f (atZero z) ∂(ξ : Measure ℝ) :=
    integral_nonneg fun z => (hj _).1
  let L := fun y => c * (u y * v y + r * ((b*u) y * J c f y)) + r * fee c (b*u) y
  have hL : ∀ᵐ y ∂slab, L y ≤ 0 ∧ (L y = 0 → 0 ≤ u y) := by
    filter_upwards [hb] with y hy
    exact strict_loss hc hy.1 hy.2 (hj y).1 (hj y).2 (mass_bounds hc.le y).2
  have hI := hi.mul_bdd (J_meas c hf).aestronglyMeasurable (ae_of_all _ hj')
  have hF := (fee_int hc.le hg hi).const_mul r
  have hW : Integrable (fun y => u y * v y + r * ((b*u) y * J c f y)) slab :=
    hU.add (hI.const_mul r)
  have hLI : Integrable L slab := (hW.const_mul c).add hF
  have hle : (∫ y, L y ∂slab) ≤ 0 := integral_nonpos_of_ae (hL.mono fun _ h => h.1)
  have hge : -((∫ p, lift k (fee c (b*u)) p ∂N) - r * ∫ y, fee c (b*u) y ∂slab)
      ≤ ∫ y, L y ∂slab := by
    unfold L
    rw [integral_add (hW.const_mul c) hF,integral_const_mul,integral_const_mul,
      integral_add hU (hI.const_mul r),integral_const_mul,eq]
    linarith only [hA,mul_nonneg hc.le h0]
  refine ⟨neg_nonpos.mp (hge.trans hle),fun hz => ?_⟩
  have hzero : (∫ y, -L y ∂slab) = 0 := by rw [integral_neg]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hL.mono fun _ h => neg_nonneg.mpr h.1) hLI.neg).mp hzero
  filter_upwards [hae,hL] with y hz' hy using hy.2 (neg_eq_zero.mp hz')

end Unified.Local20.Band

#check Unified.Local20.Band.sample
#print axioms Unified.Local20.Band.strict_loss
#print axioms Unified.Local20.Band.fee_mark
#print axioms Unified.Local20.Band.sample
