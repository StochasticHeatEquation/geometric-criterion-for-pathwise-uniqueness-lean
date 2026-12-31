import Unified.Local20.CapPair

/-! Test only up to an arbitrary pathwise cutoff. The clipping is on
the test and its scalar cost, never on the given mild equation. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

def Before (t : WithTop ℝ≥0) (y : Plane) :=
  0 < y.1.toNNReal ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ t

theorem late {u : Field} {t : WithTop ℝ≥0}
    (hz : ∀ y, ¬ Before t y → u y = 0) (c : ℝ) {x : Plane}
    (ht : ¬ (x.1.toNNReal : WithTop ℝ≥0) ≤ t) :
    J c (fun y => if u y < 0 then (1:ℝ) else 0) x = 0 := by
  unfold J
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases h : tau x < y.1
  · have hl : x.1.toNNReal < y.1.toNNReal := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal',Real.coe_toNNReal']
      exact h.trans_le (le_max_left _ _)
    have ha : ¬ Before t y := fun hy => ht ((WithTop.coe_le_coe.mpr hl.le).trans hy.2)
    simp [hz y ha]
  · simp [K,h]

theorem fee_mark {c : ℝ} (hc : 0 ≤ c) (g : Field) (k : Cut) (p : Point)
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


variable {N : Measure Point} [SigmaFinite N] {u x b : Field} {c : ℝ}
    {a : Index} {k : Cut} {W : Conv.Space} {t : WithTop ℝ≥0}

theorem sample (hc : 0 < c) (hw : Input W)
    (hb : ∀ᵐ y ∂slab, 0 ≤ b y ∧ tail a k.lo * b y ≤ c)
    (hu : Measurable u) (hu' : ∀ y, Before t y → u y = x y)
    (hz : ∀ y, ¬ Before t y → u y = 0)
    (hg : Measurable (b*u)) (hi : Integrable (b*u) slab)
    (hx : Measurable (b*x)) (ix : Integrable (b*x) slab)
    (hn : Integrable (lift k (b*x)) N) (hm : Integrable (lift k (fee c (b*u))) N)
    (he : (W + (mix N xy (lift k (b*x)) - rate a k • mix slab id (b*x) -
      potential a k.hi (b*x)) : Conv.Space) =ᵐ[slab] x) :
    let I := (∫ p, lift k (fee c (b*u)) p ∂N) - rate a k * ∫ y, fee c (b*u) y ∂slab
    0 ≤ I ∧ (I = 0 → ∀ᵐ y ∂slab, 0 ≤ u y) := by
  let r := tail a k.lo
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
  have hj' (y) : ‖J c f y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hj y).1]
    have hi' := (K_int c y).mul_bdd (c := 1) hf.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hf' z).1).trans_le (hf' z).2)
    exact (integral_mono hi' (K_int c y)
      (fun z => mul_le_of_le_one_right (K_nn _ _ _) (hf' z).2)).trans (K_le hc.le _)
  have hr : J 0 v = J c f := funext (resolvent hc.le hf hf')
  obtain ⟨hX,eq⟩ := pair hw hx ix hn he hv hv' (by rw [hr]; exact fun y => (hj y).1)
  rw [hr] at eq
  have hmatch (y : Plane) (hy : 0 < y.1.toNNReal) :
      u y = x y ∨ (J c f y = 0 ∧ v y = 0) := by
    by_cases ht : (y.1.toNNReal : WithTop ℝ≥0) ≤ t
    · exact Or.inl (hu' y ⟨hy,ht⟩)
    · have hl : J c f y = 0 := late hz c ht
      have hn' : u y = 0 := hz y (fun h => ht h.2)
      exact Or.inr ⟨hl,by rw [show v y = f y - c * J c f y from rfl,hl]; simp [f,hn']⟩
  have hux : (fun y => x y * v y) =ᵐ[slab] fun y => u y * v y := by
    filter_upwards [slab_interior] with y hy
    rcases hmatch y (Real.toNNReal_pos.mpr hy.1) with h|h
    · rw [h]
    · simp [h.2]
  have hbx : (fun y => (b*x) y * J c f y) =ᵐ[slab] fun y => (b*u) y * J c f y := by
    filter_upwards [slab_interior] with y hy
    rcases hmatch y (Real.toNNReal_pos.mpr hy.1) with h|h
    · simp [h]
    · simp [h.1]
  have hU := hX.congr hux
  rw [integral_congr_ae hux,integral_congr_ae hbx] at eq
  have hN : Integrable (fun z => lift k (b*x) z * J c f (xy z)) N :=
    hn.mul_bdd ((J_meas c hf).comp xy_meas).aestronglyMeasurable
      (ae_of_all _ fun z => hj' (xy z))
  have hA := integral_mono hm.neg (hN.const_mul c)
    (show ∀ z, -(lift k (fee c (b*u)) z) ≤ c * (lift k (b*x) z * J c f (xy z)) by
      intro z
      have h := fee_mark hc.le (b*u) k z (hj _).1 (hj _).2
      by_cases ht : z.1 ∈ Ioc (0:ℝ≥0) 1
      · rcases hmatch (xy z) (by simpa [xy] using ht.1) with hh|hh
        · simpa only [lift,Pi.mul_apply,hh] using h
        · simpa only [hh.1,mul_zero] using h
      · simp [lift,ht])
  simp only [Pi.neg_apply,integral_neg,integral_const_mul] at hA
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
  have hdiff : rate a k ≤ r := by
    unfold r
    rw [← split_tail a k]
    exact le_add_of_nonneg_right (tail_nonneg a (k.pos.trans k.lt))
  have hfee : 0 ≤ ∫ y, fee c (b*u) y ∂slab :=
    integral_nonneg fun y => mul_nonneg (mass_bounds hc.le y).1 (le_max_right _ _)
  have hge : -((∫ p, lift k (fee c (b*u)) p ∂N) - rate a k * ∫ y, fee c (b*u) y ∂slab)
      ≤ ∫ y, L y ∂slab := by
    unfold L
    rw [integral_add (hW.const_mul c) hF,integral_const_mul,integral_const_mul,
      integral_add hU (hI.const_mul r),integral_const_mul]
    unfold r at *
    linarith only [hA,mul_le_mul_of_nonneg_left eq hc.le,mul_le_mul_of_nonneg_right hdiff hfee]
  refine ⟨neg_nonpos.mp (hge.trans hle),fun hz => ?_⟩
  have hzero : (∫ y, -L y ∂slab) = 0 := by rw [integral_neg]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hL.mono fun _ h => neg_nonneg.mpr h.1) hLI.neg).mp hzero
  filter_upwards [hae,hL] with y hz' hy using hy.2 (neg_eq_zero.mp hz')


end Unified.Local20.Cap
