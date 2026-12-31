import Unified.RegularEndpointGrid

/-! Markov estimates on all edges of each expanding grid. The number of
edges grows like n times 2ⁿ; a spatial moment exponent above one gives a
summable bound for an appropriate geometric increment threshold. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift.Endpoint
open Unified.HeatStart SheTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FiniteMeasure ℝ} {q β ρ : ℝ} {C : ℝ≥0∞}

lemma measurable_evolve (hy : Measurable Y) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Measurable fun ω => evolve (Y ω) ε x := by
  have hm : Measurable (fun y => heatKernel ε (x-y)) :=
    ((continuous_heatKernel hε).comp (continuous_const.sub continuous_id)).measurable
  have he (ω) : evolve (Y ω) ε x =
      (∫⁻ y, ENNReal.ofReal (heatKernel ε (x-y)) ∂(Y ω : Measure ℝ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => heatKernel_nonneg _ _)
      hm.aestronglyMeasurable
  simp_rw [he]
  exact ((Measure.measurable_lintegral hm.ennreal_ofReal).comp
    (measurable_subtypeVal.comp hy)).ennreal_toReal

def ratio (q β ρ : ℝ) := (1/2:ℝ)^β / ρ^q

lemma ratio_choice (hq : 0 < q) (hb : 1 < β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 2 * ratio q β ρ < 1 := by
  have hh : (1/2:ℝ)^β < 1/2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) hb
  have ht : Tendsto (fun x : ℝ => x ^ q) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Real.continuous_rpow_const hq.le).continuousWithinAt
      (x:=(1:ℝ)) (s:=Iio 1) |>.tendsto
  obtain ⟨r,hr,hr',hd⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1)) (s:=Iio 1)).and
      ((show ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 from self_mem_nhdsWithin).and (ht.eventually
        (lt_mem_nhds (show 2 * (1/2:ℝ)^β < 1 by linarith))))).exists
  refine ⟨r,hr,hr',?_⟩
  rw [ratio,← mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos hr _)]
  exact hd

private lemma power_swap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (a : ℝ) :
    (x^n)^a = (x^a)^n := by
  rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]

private lemma edge_bound {Z : Ω → ℝ} (hm : Measurable Z)
    (hq : 0 < q) (hb : 1 < β) (hr : 0 < ρ) (n : ℕ)
    (h : (∫⁻ ω, ENNReal.ofReal |Z ω| ^ q ∂P) ≤ C * ENNReal.ofReal ((1/2:ℝ)^n) ^ β) :
    P {ω | ρ^n < |Z ω|} ≤ C * ENNReal.ofReal ((ratio q β ρ)^n) := by
  have ht : 0 < (ρ^n)^q := by positivity
  have hm' := ((continuous_abs.measurable.comp hm).ennreal_ofReal.pow_const q).aemeasurable (μ:=P)
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm'
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).trans
      ((ENNReal.div_le_div_right h _).trans_eq ?_))
  · intro ω hw
    change ENNReal.ofReal ((ρ^n)^q) ≤ ENNReal.ofReal |Z ω| ^ q
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (le_of_lt hw) hq.le)
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ β),
      ratio,div_pow ((1/2:ℝ)^β) (ρ^q),← power_swap (by norm_num : (0:ℝ) ≤ 1/2),← power_swap hr.le,
      ENNReal.ofReal_div_of_pos ht,mul_div_assoc]

def fee (C : ℝ≥0∞) (a : ℝ) (n : ℕ) := C * ENNReal.ofReal (2 * n * (2*a)^n)

lemma fee_finite (hC : C ≠ ∞) {a : ℝ} (ha : 0 ≤ a) (ha' : 2*a < 1) :
    ∑' n, fee C a n ≠ ∞ := by
  unfold fee
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top hC (Summable.tsum_ofReal_ne_top ?_)
  have hh := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖2*a‖ < 1 by rw [Real.norm_of_nonneg (by positivity)]; exact ha')
  simpa only [pow_one,mul_assoc] using hh.mul_left 2

lemma level_bound (hy : Measurable Y) (hq : 0 < q) (hb : 1 < β)
    (hr : 0 < ρ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (h : ∀ (x z : ℝ), |x-z| ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal |evolve (Y ω) ε x - evolve (Y ω) ε z| ^ q ∂P) ≤
        C * ENNReal.ofReal |x-z| ^ β) :
    P {ω | ∃ k ∈ edges n, ρ^n < |evolve (Y ω) ε (grid n k) -
      evolve (Y ω) ε (grid n (k+1))|} ≤ fee C (ratio q β ρ) n := by
  rw [show {ω | ∃ k ∈ edges n, ρ^n < |evolve (Y ω) ε (grid n k) - evolve (Y ω) ε (grid n (k+1))|} =
      ⋃ k ∈ edges n, {ω | ρ^n < |evolve (Y ω) ε (grid n k) - evolve (Y ω) ε (grid n (k+1))|} by ext; simp]
  refine (measure_biUnion_finset_le (μ:=P) (edges n) _).trans ?_
  have hs (k : ℤ) : |grid n k - grid n (k+1)| = (1/2:ℝ)^n := by
    rw [grid,grid,← sub_div,Int.cast_add,Int.cast_one,sub_add_cancel_left,abs_div,
      abs_neg,abs_one,abs_of_pos (by positivity),div_pow,one_pow]
  refine le_trans (Finset.sum_le_sum (fun k _ =>
    edge_bound (C:=C) ((measurable_evolve hy hε (grid n k)).sub
      (measurable_evolve hy hε (grid n (k+1)))) hq hb hr n ?_)) ?_
  · rw [← hs k]
    exact h _ _ (by rw [hs]; exact pow_le_one₀ (by norm_num) (by norm_num))
  · have he : (edges n).card = 2*n*2^n := by
      rw [edges,Int.card_Ico,sub_neg_eq_add,← two_mul,← mul_assoc]
      norm_cast
    rw [Finset.sum_const,he,nsmul_eq_mul,fee,mul_pow,← mul_assoc (2*(n:ℝ)),ENNReal.ofReal_mul
      (by positivity : (0:ℝ) ≤ 2*n*2^n)]
    rw [show (2:ℝ)*n*2^n = ↑(2*n*2^n:ℕ) by push_cast; rfl,ENNReal.ofReal_natCast]
    exact le_of_eq (mul_left_comm _ _ _)

end Unified.Shift.Endpoint
