import Unified.ClockCutoff
import Unified.Poisson

open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable (a : Index) {B c : ℝ}

def tailConstant (a : Index) (B : ℝ) := coefficient a / (a.val * B ^ a.val)

theorem tailConstant_pos (hB : 0 < B) : 0 < tailConstant a B :=
  div_pos (coefficient_pos a) (mul_pos (zero_lt_one.trans a.property.1)
    (Real.rpow_pos_of_pos hB _))

/-- The exact upper tail of the original stable mark intensity. -/
theorem marks_above (hc : 0 < c) :
    marks a (Ioi c) = ENNReal.ofReal (coefficient a / (a.val * c ^ a.val)) := by
  have ha := zero_lt_one.trans a.property.1
  have hp : -1-a.val < -1 := by linarith
  rw [marks, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hc.le)]
  have hi : IntegrableOn (density a) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt hp hc).const_mul _
  have hn : 0 ≤ᵐ[volume.restrict (Ioi c)] density a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (density_pos a (hc.trans hz)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  unfold density
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hc,
    show -1-a.val+1 = -a.val by ring, Real.rpow_neg hc.le]
  field_simp

theorem mark_tail (hB : 0 < B) (hc : 0 ≤ c) :
    marks a {z | B < c*z} = ENNReal.ofReal (tailConstant a B) * ENNReal.ofReal (c^a.val) := by
  have ha := zero_lt_one.trans a.property.1
  rcases hc.eq_or_lt with h|h
  · subst c
    simp [Real.zero_rpow ha.ne',hB.not_gt]
  have he : {z | B < c*z} = Ioi (B/c) := by
    ext z
    exact (div_lt_iff₀' h).symm
  rw [he, marks_above a (div_pos hB h), ← ENNReal.ofReal_mul (tailConstant_pos a hB).le]
  congr 1
  unfold tailConstant
  rw [Real.div_rpow hB.le h.le]
  field_simp

end Unified.Stable

namespace Unified.Clock
open Unified.Stable

/-- Transfer a nonnegative time integral to the comap used in Stable.intensity. -/
theorem time_comap (T : ℝ≥0) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioc (0:ℝ) (T:ℝ), g s) =
      ∫⁻ s in Ioc 0 T, g (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by
    ext s
    simp
  rw [← he.lintegral_map g, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {u : Paths.Field Ω} {γ B : ℝ}

def jumps (T : ℝ≥0) (R : ℕ) (B γ : ℝ) (u : Paths.Field Ω) (ω : Ω) : Set Point :=
  {p | p.1 ∈ Ioc 0 T ∧ B < test R p.2.1 * (u p.1 ω p.2.1 : ℝ)^γ * p.2.2}

theorem measurable_jumps (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (R : ℕ) (B γ : ℝ) (ω : Ω) : MeasurableSet (jumps T R B γ u ω) := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono h le_rfl) le_rfl
  have hv : Measurable (fun p : Point => u p.1 ω p.2.1) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd.fst)
  have ht : Measurable (fun p : Point => test R p.2.1) :=
    (test_smooth R).1.continuous.measurable.comp measurable_snd.fst
  exact (measurable_fst measurableSet_Ioc).inter (measurableSet_lt measurable_const
    ((ht.mul ((measurable_coe_nnreal_real.comp hv).pow_const γ)).mul measurable_snd.snd))

theorem jumps_intensity (a : Index) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (R : ℕ) (B γ : ℝ) (ω : Ω) :
    intensity a (jumps T R B γ u ω) =
    ∫⁻ s in Ioc 0 T, ∫⁻ y, marks a {z | B < test R y * (u s ω y : ℝ)^γ * z}
      ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal) := by
  have hm := measurable_jumps hu T R B γ ω
  rw [intensity, Measure.prod_apply hm, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  rw [Measure.prod_apply (measurable_prodMk_left hm)]
  by_cases hs : s ∈ Ioc 0 T
  · rw [indicator_of_mem hs]
    simp only [jumps, preimage_ofPred_eq, hs, true_and]
  · rw [indicator_of_notMem hs]
    simp only [jumps,preimage_ofPred_eq,hs,false_and,ofPred_false,preimage_empty,measure_empty,lintegral_zero]

/-- The proportionality constant is strictly positive and finite, independently
of the cutoff, the density and the time horizon. -/
def tailFactor (a : Index) (B : ℝ) := (ENNReal.ofReal (tailConstant a B))⁻¹

theorem tailFactor_lt_top (a : Index) (hB : 0 < B) : tailFactor a B < ∞ :=
  lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (tailConstant_pos a hB)).ne')

theorem core_le_jump_intensity (a : Index) (hB : 0 < B) (hj : 0 ≤ a.val*γ)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) (T : ℝ≥0) (R : ℕ) :
    (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)}, power u (a.val*γ) ω p ∂spaceTime T) ≤
      tailFactor a B * intensity a (jumps T R B γ u ω) := by
  have hBorel : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} :=
    measurableSet_le continuous_snd.abs.measurable measurable_const
  have ht := (tailFactor_lt_top a hB).ne
  rw [← lintegral_indicator hBorel, spaceTime,
    lintegral_prod _ ((measurable_power hu _ ω).indicator hBorel).aemeasurable,
    time_comap, jumps_intensity a hu, ← lintegral_const_mul' _ _ ht]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ ht]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : |y| ≤ (R:ℝ)
  · have hc : (0:ℝ) ≤ (u s ω y : ℝ) := (u s ω y).2
    rw [indicator_of_mem (show ((s:ℝ),y) ∈ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h),
      test_core h, one_mul, mark_tail a hB (Real.rpow_nonneg hc γ), ← mul_assoc, tailFactor,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tailConstant_pos a hB)).ne'
        ENNReal.ofReal_ne_top, one_mul, ← Real.rpow_mul hc, mul_comm γ a.val,
      ← ENNReal.ofReal_rpow_of_nonneg hc hj, ENNReal.ofReal_coe_nnreal]
    simp [power]
  · rw [indicator_of_notMem (show ((s:ℝ),y) ∉ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h)]
    exact bot_le

end Unified.Clock

namespace Unified.Stable

theorem integral_tail_indicator (a : Index) {B c : ℝ} (hB : 0 < B) (hc : 0 ≤ c) :
    Integrable ({z : ℝ | B < c*z}.indicator (fun _ => (1:ℝ))) (marks a) ∧
    (∫ z, {z : ℝ | B < c*z}.indicator (fun _ => (1:ℝ)) z ∂marks a) =
      tailConstant a B * c^a.val := by
  have hm : MeasurableSet {z : ℝ | B < c*z} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  constructor
  · apply (integrable_indicator_iff hm).mpr
    refine integrableOn_const ?_
    rw [mark_tail a hB hc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  · rw [integral_indicator hm, setIntegral_const, Measure.real, mark_tail a hB hc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (tailConstant_pos a hB).le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hc _), smul_eq_mul, mul_one]

end Unified.Stable

namespace Unified.Clock
open Unified.Stable Filter

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {u : Paths.Field Ω} {γ B : ℝ}

def fullJump (T : ℝ≥0) (B γ : ℝ) (u : Paths.Field Ω) (ω : Ω) : Set Point :=
  {p | p.1 ∈ Ioc 0 T ∧ B < (u p.1 ω p.2.1 : ℝ)^γ * p.2.2}

omit m in
theorem fullJump_subset (T : ℝ≥0) (B γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    fullJump T B γ u ω ⊆ ⋃ R : ℕ, jumps T R B γ u ω := by
  intro p hp
  obtain ⟨R,hR⟩ := exists_nat_gt |p.2.1|
  refine mem_iUnion.mpr ⟨R,hp.1,?_⟩
  rw [test_core hR.le, one_mul]
  exact hp.2

omit m in
theorem fullJump_null (N : Measure Point) (T : ℝ≥0) (B γ : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (hn : ∀ R, N (jumps T R B γ u ω) = 0) :
    N (fullJump T B γ u ω) = 0 :=
  measure_mono_null (fullJump_subset T B γ u ω) (measure_iUnion_null hn)

omit m in
theorem jumps_subset_full (T : ℝ≥0) (R : ℕ) (hB : 0 < B)
    (γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    jumps T R B γ u ω ⊆ fullJump T B γ u ω := by
  rintro p ⟨ht,h⟩
  rw [mul_assoc] at h
  refine ⟨ht,h.trans_le (mul_le_of_le_one_left ?_ (show test R p.2.1 ≤ 1 from bump.le_one))⟩
  exact (pos_of_mul_pos_right (hB.trans h) (test_nonneg R p.2.1)).le

theorem measurable_fullJump (hu : Paths.PredictableField F.predictable u) (hB : 0 < B)
    (T : ℝ≥0) (γ : ℝ) (ω : Ω) : MeasurableSet (fullJump T B γ u ω) := by
  rw [Subset.antisymm (fullJump_subset T B γ u ω)
    (iUnion_subset fun R => jumps_subset_full T R hB γ u ω)]
  exact MeasurableSet.iUnion fun R => measurable_jumps hu T R B γ ω

theorem finite_of_fullJump (a : Index) (hB : 0 < B) (hj : 0 ≤ a.val*γ)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) (T : ℝ≥0)
    (hfin : intensity a (fullJump T B γ u ω) < ∞) :
    (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  let S (R : ℕ) := {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)}
  have hS : ∀ R, MeasurableSet (S R) :=
    fun _ => measurableSet_le continuous_snd.abs.measurable measurable_const
  let g (R : ℕ) := (S R).indicator (power u (a.val*γ) ω)
  have hg : ∀ R, Measurable (g R) := fun R => (measurable_power hu _ ω).indicator (hS R)
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (tailFactor_lt_top a hB) hfin)
  calc
    _ ≤ ∫⁻ p, liminf (fun R => g R p) atTop ∂spaceTime T := by
      apply lintegral_mono
      intro p
      obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
      refine le_liminf_of_le (h := ?_)
      filter_upwards [eventually_ge_atTop n] with R hR
      have hp : p ∈ S R := hn.le.trans (Nat.cast_le.mpr hR)
      exact le_of_eq (indicator_of_mem hp _).symm
    _ ≤ liminf (fun R => ∫⁻ p, g R p ∂spaceTime T) atTop := lintegral_liminf_le hg
    _ ≤ _ := by
      refine liminf_le_of_le (h := ?_)
      intro b hb
      obtain ⟨R,hR⟩ := hb.exists
      simp only [g, lintegral_indicator (hS R)] at hR
      exact hR.trans ((core_le_jump_intensity a hB hj hu ω T R).trans
        (mul_le_mul_right (measure_mono (jumps_subset_full T R hB γ u ω)) _))

omit m in
/-- A bounded trajectory cannot realize a tested jump larger than the mass
level when the mark measure is carried by atoms with the stated jump law. -/
theorem jumps_null_of_relation (N : Measure Point) {Y : Trajectory} {T : ℝ≥0}
    {L : ℕ} (hb : Below Y T L) (R : ℕ) (γ : ℝ) (u : Paths.Field Ω) (ω : Ω)
    (ha : ∀ᵐ p ∂N, N {p} ≠ 0)
    (hrel : ∀ p : Point, N {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      test R p.2.1 * (u p.1 ω p.2.1 : ℝ)^γ * p.2.2 ≤
        (∫ y, test R y ∂FiniteMeasure.toMeasure (Y p.1)) -
          (∫ y, test R y ∂FiniteMeasure.toMeasure (Y.leftLim p.1))) :
    N (jumps T R L γ u ω) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha] with p hp
  rintro ⟨ht,hj⟩
  have htst : ∀ y, ‖test R y‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg (test_nonneg R y)]
    exact bump.le_one
  have hupper := pairing_bound htst (Y p.1)
  rw [one_mul,Real.norm_eq_abs] at hupper
  exact (hb p.1 ⟨ht.1.le,ht.2⟩).not_ge
    ((hj.trans_le (hrel p hp ht)).le.trans
      ((sub_le_self _ (integral_nonneg (test_nonneg R))).trans
        ((le_abs_self _).trans hupper)))

end Unified.Clock
