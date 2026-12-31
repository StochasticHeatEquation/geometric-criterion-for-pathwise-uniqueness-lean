import Actual.Tile
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit

open Metric
variable {N K m : ℕ} {z : Plane} {a : ℝ}

def past (m : ℕ) (c : Node) := closedBall (origin m c) (rad m)

def coeff (m : ℕ) (c : Node) (u : Plane → ℝ) := ⨍ z in past m c, u z

def simple (N K m : ℕ) (u : Plane → ℝ) (z : Plane) :=
  ∑ c ∈ grid N K m, (tile m c).indicator (fun _ => coeff m c u) z

theorem simple_meas (N K m : ℕ) (u : Plane → ℝ) : Measurable (simple N K m u) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator (tile_meas ..)

theorem at_home (u : Plane → ℝ) (z : Plane) :
    simple N K m u z = if home m z ∈ grid N K m then coeff m (home m z) u else 0 := by
  unfold simple
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem _ h,indicator_of_mem ((tile_iff ..).mpr rfl)]
    exact fun c _ hc => indicator_of_notMem (mt (tile_iff m c z).mp hc) _
  next h =>
    exact Finset.sum_eq_zero fun c hc => indicator_of_notMem
      (fun hu => h ((tile_iff m c z).mp hu ▸ hc)) _

theorem outside (u : Plane → ℝ) (hz : z.2 ∉ span K) : simple N K m u z = 0 := by
  rw [at_home,ite_eq_right]
  intro h
  have he := fits h
  have hl := ((tile_iff m (home m z) z).mpr rfl).2
  exact hz ⟨he.2.2.1.trans_lt hl.1,hl.2.trans he.2.2.2⟩

theorem past_bound {u : Plane → ℝ} {M : ℝ} (h : ∀ z, ‖u z‖ ≤ M)
    (m : ℕ) (c : Node) : ‖coeff m c u‖ ≤ M := by
  have h0 := (norm_nonneg (u 0)).trans (h 0)
  let t := volume.real (past m c)
  have ht : 0 ≤ t := measureReal_nonneg
  rw [coeff,setAverage_eq,smul_eq_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ht)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top (fun z _ => h z))
    (inv_nonneg.mpr ht)) ?_
  change t⁻¹ * (M * t) ≤ M
  rcases ht.eq_or_lt with he|hp
  · simpa [← he] using h0
  · exact le_of_eq (by field_simp)

theorem simple_bound {u : Plane → ℝ} {M : ℝ} (h : ∀ z, ‖u z‖ ≤ M)
    (N K m : ℕ) (z : Plane) : ‖simple N K m u z‖ ≤ M := by
  rw [at_home]
  split
  · exact past_bound h _ _
  · rw [norm_zero]; exact (norm_nonneg _).trans (h z)

theorem tile_limit {u : Plane → ℝ} {M : ℝ} (hu : Measurable u)
    (hb : ∀ z, ‖u z‖ ≤ M) (hs : ∀ z : Plane, z.2 ∉ span K → u z = 0) (N : ℕ) :
    ∀ᵐ z ∂Clock.spaceTime N, Tendsto (fun m => simple N K m u z) atTop (𝓝 (u z)) := by
  have hi : LocallyIntegrable u volume :=
    (locallyIntegrable_const M).mono hu.aestronglyMeasurable
      (ae_of_all _ fun z => (hb z).trans (le_abs_self _))
  rw [on_strip]
  filter_upwards [ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average volume hi 3),
    ae_restrict_mem (show MeasurableSet (strip N) from measurableSet_Ioc.prod MeasurableSet.univ)]
    with z hz ht
  by_cases hx : z.2 ∈ span K
  · have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
    rw [mul_zero] at he
    apply (hz (fun m => origin m (home m z)) rad rad_lim (Eventually.of_forall (fun m => near m z))).congr'
    filter_upwards [he.eventually (gt_mem_nhds ht.1.1)] with m hm
    have he' : z.1 ≤ (N:ℝ) := by simpa using ht.1.2
    rw [at_home,ite_eq_left (home_fits he' hx hm)]
    rfl
  · rw [hs z hx]
    exact tendsto_const_nhds.congr' (.of_forall fun _ => (outside u hx).symm)

theorem simple_gap (ha : 0 < a) {u : Plane → ℝ} {M : ℝ} (hu : Measurable u)
    (hb : ∀ z, ‖u z‖ ≤ M) (hs : ∀ z : Plane, z.2 ∉ span K → u z = 0) (N : ℕ) :
    Tendsto (fun m => gap a N (simple N K m u) u) atTop (𝓝 0) := by
  let A : Set Plane := univ ×ˢ span K
  have hm : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Ioc
  refine gap_dct ha (fun m => simple_meas ..) hu
    (A.indicator fun _ => ENNReal.ofReal (M+M)^a) ?_ ?_ (tile_limit hu hb hs N)
  · rw [lintegral_indicator hm,setLIntegral_const,Clock.spaceTime,Measure.prod_prod,
      Measure.restrict_apply_univ,Real.volume_Ioc,span,Real.volume_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg ha.le ENNReal.ofReal_ne_top).ne
      (by finiteness)
  · intro m
    filter_upwards with z
    by_cases hz : z.2 ∈ span K
    · rw [indicator_of_mem (show z ∈ A from ⟨mem_univ _,hz⟩),← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        ((norm_sub_le ..).trans (add_le_add (simple_bound hb _ _ _ _) (hb _)))) ha.le
    · simp [outside u hz,hs z hz,ENNReal.zero_rpow_of_pos ha]
end SHEClosed.Actual.Limit
