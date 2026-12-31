import Unified.Local16.Overshoot
import Unified.Theory10.Retained

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Stable Unified.Theory10 Unified.Shift
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut

def invHeight (a : Index) (δ u : ℝ) :=
  ((a.val-1)*u / (δ*coefficient a)) ^ (a.val-1)⁻¹

theorem balance (a : Index) {δ u : ℝ} (hd : 0 < δ) (hu : 0 ≤ u) :
    (∫ z in {z : ℝ | 1 < invHeight a δ u * z}, z ∂marks a) = u/δ := by
  have ap := sub_pos.mpr a.property.1
  have cp := coefficient_pos a
  rcases hu.eq_or_lt with h|hp
  · subst u
    simp [invHeight,Real.zero_rpow (inv_pos.mpr ap).ne',show ¬ (1:ℝ) < 0 by norm_num]
  have p : 0 < invHeight a δ u := by unfold invHeight; positivity
  have eq : {z : ℝ | 1 < invHeight a δ u * z} = Ioi (1 / invHeight a δ u) := by
    ext z
    change 1 < invHeight a δ u * z ↔ 1 / invHeight a δ u < z
    rw [div_lt_iff₀' p]
  rw [eq, Unified.Local16.first_above a (one_div_pos.mpr p),one_div,
    Real.inv_rpow p.le,← Real.rpow_neg p.le,show -(1-a.val) = a.val-1 by ring]
  have q := div_pos (mul_pos ap hp) (mul_pos hd cp)
  unfold invHeight
  rw [← Real.rpow_mul q.le,inv_mul_cancel₀ ap.ne',Real.rpow_one]
  field_simp

def band (a : Index) (δ : ℝ) (f : ℝ → ℝ) :=
  {p : ℝ × ℝ | 1 < invHeight a δ (f p.1) * p.2}

theorem band_data (a : Index) {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x) :
    MeasurableSet (band a δ f) ∧
    (volume.prod (marks a)) (band a δ f) ≠ ∞ := by
  have ap := sub_pos.mpr a.property.1
  have cp := coefficient_pos a
  let q := fun y => invHeight a δ (f y)
  have cq : Continuous q := by
    unfold q invHeight
    exact ((continuous_const.mul hf).div_const _).rpow_const (fun _ => Or.inr (inv_pos.mpr ap).le)
  have mq : MeasurableSet (band a δ f) :=
    measurableSet_lt measurable_const ((cq.measurable.comp measurable_fst).mul measurable_snd)
  obtain ⟨C,hC⟩ := (sf.image cq).bddAbove
  let R := |C|+1
  have rp : 0 < R := by unfold R; positivity
  have sub : band a δ f ⊆ tsupport f ×ˢ Ioi (1/R) := by
    intro p h
    change 1 < q p.1 * p.2 at h
    have pos : 0 ≤ q p.1 := Real.rpow_nonneg
      (div_nonneg (mul_nonneg ap.le (nf _)) (mul_pos hd cp).le) _
    have z : 0 < p.2 := pos_of_mul_pos_right (zero_lt_one.trans h) pos
    have m : p.1 ∈ tsupport f := by
      apply subset_tsupport
      intro hz
      simp [q,invHeight,hz,Real.zero_rpow (inv_pos.mpr ap).ne'] at h
      norm_num at h
    have le : q p.1 ≤ R :=
      (hC (show q p.1 ∈ q '' tsupport f from ⟨_,m,rfl⟩)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨m,(div_lt_iff₀' rp).mpr (h.trans_le (mul_le_mul_of_nonneg_right le z.le))⟩
  refine ⟨mq,ne_top_of_le_ne_top ?_ (measure_mono sub)⟩
  rw [Measure.prod_prod,marks_above a (one_div_pos.mpr rp)]
  exact ENNReal.mul_ne_top sf.measure_lt_top.ne ENNReal.ofReal_ne_top

abbrev time : Measure ℝ≥0 := (volume : Measure ℝ).comap NNReal.toReal

theorem duration (b d : ℝ≥0) : time (Ioc b (b+d)) = ENNReal.ofReal d := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [time,Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image' hs)
    _ measurableSet_Ioc,NNReal.image_coe_Ioc, Real.volume_Ioc,NNReal.coe_add,add_sub_cancel_left]

def remove (a : Index) (b d : ℝ≥0) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x) : Window a where
  carrier := Ioc b (b+d) ×ˢ band a d f
  measurable := measurableSet_Ioc.prod (band_data a (NNReal.coe_pos.mpr hd) hf sf nf).1
  finite := by
    change (time.prod (volume.prod (marks a))) _ ≠ ∞
    rw [Measure.prod_prod,duration]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (band_data a (NNReal.coe_pos.mpr hd) hf sf nf).2

theorem cost_independent (a : Index) (b d : ℝ≥0) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x) :
    intensity a (remove a b d hd hf sf nf).carrier =
      ENNReal.ofReal d * volume.prod (marks a) (band a d f) := by
  change time.prod (volume.prod (marks a)) (Ioc b (b+d) ×ˢ band a d f) = _
  rw [Measure.prod_prod,duration]

#check balance
#print axioms balance
#print axioms band_data
#print axioms duration
#print axioms remove
#print axioms cost_independent
end SHEUnified.K3.Cut
