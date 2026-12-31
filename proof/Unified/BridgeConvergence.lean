import Unified.BridgeApprox
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

def risk (a : Index) (P : Measure Ω) (g : Ω × Point → ℝ) (T : ℝ≥0) :=
  ∫⁻ ω, min 1 (spent a g ω T) ∂P

theorem risk_meas (h : MarkedPredictable F g) (a : Index) (T : ℝ≥0) :
    Measurable (fun ω => min 1 (spent a g ω T)) :=
  measurable_const.min ((spent_adapted h a T).mono (F.le T) le_rfl)

theorem risk_stop (h : MarkedPredictable F g) (a : Index) (P : Measure Ω) (T : ℝ≥0) :
    P {ω | 1 < spent a g ω T} ≤ risk a P g T := by
  have hs := meas_ge_le_lintegral_div (μ := P) (risk_meas h a T).aemeasurable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ENNReal.one_ne_top
  rw [div_one] at hs
  refine (measure_mono ?_).trans hs
  intro ω hω
  change 1 ≤ min 1 (spent a g ω T)
  exact le_min le_rfl (le_of_lt hω)

theorem risk_gate (h : SimpleWindow a F g) (P : Measure Ω) (T : ℝ≥0) :
    (∫⁻ z, cost ((gate a g T).indicator g z) ∂P.prod (intensity a)) ≤ risk a P g T := by
  have hm := gate_pred h.pred h.finite T
  rw [lintegral_prod (fun z => cost ((gate a g T).indicator g z)) (cost_cont.measurable.comp hm.measurable).aemeasurable]
  exact lintegral_mono fun ω => by
    letI := h.finite ω
    exact gate_le ω T

theorem cost_diff {x y z : ℝ} (hx : |x| ≤ |z|) (hy : |y| ≤ |z|) :
    cost (x-y) ≤ 4 * cost z := by
  have hm : ‖x-y‖ₑ ≤ 2 * ‖z‖ₑ := by
    rw [two_mul,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le x y).trans (add_le_add hx hy))
  unfold cost
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ≥0∞) ≤ 4)]
  apply le_min
  · refine (min_le_left ..).trans ((pow_le_pow_left₀ (by exact bot_le) hm 2).trans_eq ?_)
    rw [mul_pow]; norm_num
  · exact (min_le_right ..).trans (hm.trans (mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 4) _))

variable {u v : ℕ → Ω × Point → ℝ}

theorem risk_tendsto (hg : LocalCost a P g) (hu : Approx a F g u) (hv : Approx a F g v)
    (T : ℝ≥0) :
    Tendsto (fun nm : ℕ × ℕ => risk a P (u nm.1 - v nm.2) T) atTop (𝓝 0) := by
  unfold risk
  have h0 : (0:ℝ≥0∞) = ∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun nm => risk_meas ((hu.finite nm.1).sub (hv.finite nm.2)).pred a T)
    (.of_forall fun _ => ae_of_all _ fun _ => min_le_left ..) (by simp) ?_
  filter_upwards [hg T] with ω hω
  have hs : Tendsto (fun nm : ℕ × ℕ => spent a (u nm.1 - v nm.2) ω T) atTop (𝓝 0) := by
    let μ := (intensity a).restrict {p : Point | p.1 ≤ T}
    have hz : (0:ℝ≥0∞) = ∫⁻ _ : Point, (0:ℝ≥0∞) ∂μ := by simp
    rw [hz]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun p => 4 * cost (g (ω,p)))
      (.of_forall fun nm => cost_cont.measurable.comp
        (((hu.finite nm.1).sub (hv.finite nm.2)).pred.measurable.comp
          (measurable_const.prodMk measurable_id)))
      (.of_forall fun nm => ae_of_all _ fun p => cost_diff (hu.dom nm.1 _) (hv.dom nm.2 _)) ?_ ?_
    · rw [lintegral_const_mul' _ _ (by norm_num)]
      exact ENNReal.mul_ne_top (by norm_num) hω.ne
    · filter_upwards with p
      have h1 : Tendsto (fun nm : ℕ × ℕ => nm.1) atTop atTop :=
        tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1
      have h2 : Tendsto (fun nm : ℕ × ℕ => nm.2) atTop atTop :=
        tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2
      simpa only [sub_self,cost_zero] using! (cost_cont.tendsto _).comp
        (((hu.lim (ω,p)).comp h1).sub ((hv.lim (ω,p)).comp h2))
  simpa only [min_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hs
end Unified.Stable
