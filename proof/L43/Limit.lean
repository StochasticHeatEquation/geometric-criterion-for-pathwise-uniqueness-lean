import L43.Split

/-! Small jumps vanish in undiscounted mean square for arbitrary sequences,
with one predictable cap solution chosen in advance. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}

include hm in
theorem second_zero (a : Index) (hd : ∀ j, ε j ≤ M)
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => second a (ε j)) atTop (𝓝 0) := by
  let μ := (marks a).restrict (Ioc 0 M)
  have h (j : ℕ) : second a (ε j) =
      ∫⁻ z, (Ioc 0 (ε j)).indicator (fun z : ℝ => ‖z‖ₑ ^ 2) z ∂μ := by
    rw [lintegral_indicator measurableSet_Ioc]
    unfold μ
    rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (hd j))]
    rfl
  simp_rw [h]
  have hz : (∫⁻ _ : ℝ, (0:ℝ≥0∞) ∂μ) = 0 := by simp
  rw [← hz]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun z : ℝ => ‖z‖ₑ ^ 2)
    (.of_forall fun j => ((measurable_id.eNorm.pow_const (2:ℕ)).indicator
      measurableSet_Ioc)) (.of_forall fun j => ae_of_all _ fun z => ?_)
    (second_fin hm a) ?_
  · by_cases hi : z ∈ Ioc 0 (ε j) <;> simp [hi]
  filter_upwards with z
  apply tendsto_const_nhds.congr'
  by_cases h0 : 0 < z
  · filter_upwards [he.eventually (gt_mem_nhds h0)] with j hj
    exact (indicator_of_notMem (show z ∉ Ioc 0 (ε j) from
      fun h => (not_le.mpr hj) h.2) _).symm
  filter_upwards with j
  exact (indicator_of_notMem (show z ∉ Ioc 0 (ε j) from fun h => h0 h.1) _).symm

include hm in
theorem rate_zero (a : Index) (L η : ℝ) (hd : ∀ j, ε j ≤ M)
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ENNReal.ofReal (noiseRate (second a (ε j)).toNNReal L η))
      atTop (𝓝 0) := by
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (second_zero hm a hd he)).sqrt
  have hr := ((ht.const_mul (Real.sqrt coeff)).mul_const L).mul_const (η ^ (-(1/4):ℝ))
  simpa only [noiseRate,Function.comp_def,ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_zero,Real.sqrt_zero,mul_zero,zero_mul,ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem energy_power (hp : PredictableField F u) (P : Measure Ω) (T : ℝ≥0) :
    energy P T 0 u = ∫⁻ ω, power T univ u ω ∂P := by
  apply lintegral_congr
  intro ω
  simp only [power_slice (show Pred F u from hp),LinearInputs16.cost,w,zero_div,neg_zero,
    zero_mul,Real.exp_zero,one_mul]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem field_of_square_limit (hp : ∀ j, PredictableField F (H j))
    (hq : PredictableField F u) (hs : ∀ j, Square P T univ (H j)) (hu' : Square P T univ u)
    (he : Tendsto (fun j => energy P T 0 (H j - u)) atTop (𝓝 0)) :
    FieldLimit F P T H u := by
  refine ⟨hp,hq,hs,hu',?_⟩
  rw [tendstoInMeasure_iff_dist]
  intro b hb'
  let d := ENNReal.ofReal b ^ 2
  have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb').ne'
  have ht := ENNReal.Tendsto.div_const he (Or.inr hd)
  rw [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro j
  have hj : Pred F (H j - u) := sub_pred (hp j) hq
  dsimp only
  rw [energy_power (sub_pred (hp j) hq)]
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (power_meas hj T univ).aemeasurable hd (by unfold d; finiteness))
  intro ω hw
  have hm : Measurable (vecTest (H j - u) ω) := (vec_meas hj).comp measurable_prodMk_left
  change d ≤ power T univ (H j - u) ω
  rw [power,← lp_sq hm.aestronglyMeasurable]
  change b ≤ dist (lpNorm (vecTest (H j) ω - vecTest u ω) 2 (box T univ)) 0 at hw
  rw [dist_zero_right,Real.norm_of_nonneg lpNorm_nonneg] at hw
  exact pow_le_pow_left₀ zero_le
    ((ENNReal.ofReal_le_ofReal hw).trans ENNReal.ofReal_toReal_le) 2

include hu hb hm hc in
theorem killed_band_square_limit
    (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M) (he : Tendsto ε atTop (𝓝 0))
    (hx : ∀ j, Solves D A T U (ε j) M c (H j) G)
    (hy : Solves D A T U 0 M c v G)
    (hf : ∀ j, energy P T 0 (H j) ≠ ∞) (hg : energy P T 0 v ≠ ∞) :
    Tendsto (fun j => energy P T 0 (H j - v)) atTop (𝓝 0) ∧ FieldLimit F P T H v := by
  obtain ⟨η,hη,hr⟩ := half_rate (capCost a M T U).toNNReal L
  have hs := ENNReal.Tendsto.mul_const (rate_zero hm a L η hd he)
    (Or.inr (show normη P T η v ≠ ∞ from ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (ne_top_of_le_ne_top hg (energy_upper v hη))))
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (η*T)))
    (ENNReal.Tendsto.pow (n := 2) (ENNReal.Tendsto.const_mul (a := 2) hs (Or.inr (by norm_num))))
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [zero_mul,mul_zero,zero_pow (show (2:ℕ) ≠ 0 by decide)] at ht
  have h : Tendsto (fun j => energy P T 0 (H j - v)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro j
    refine (energy_lower (H j - v) hη).trans (mul_le_mul_right ?_ _)
    rw [← norm_square]
    exact pow_le_pow_left₀ zero_le (stability D hu hb hm A hc (hε j) (hd j) hη hr
      (hx j) hy (hf j) hg) 2
  exact ⟨h,field_of_square_limit (fun j => (hx j).1) hy.1 (fun j => (hx j).2.1) hy.2.1 h⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.killed_band_square_limit
