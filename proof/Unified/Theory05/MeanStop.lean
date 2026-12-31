import Unified.Theory05.MeanAverage

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean

variable {Y M : ℝ≥0 → Ω → ℝ} {a c : ℝ} {T : ℝ≥0}

def Below (Y M : ℝ≥0 → Ω → ℝ) (a c : ℝ) (T : ℝ≥0) (ω : Ω) :=
  ∀ t ≤ T, 0 ≤ Y t ω ∧ Y t ω ≤ c + M t ω + a * ∫ x in Ioc (0:ℝ) t, Y x.toNNReal ω

theorem slice (r : ℝ≥0) (b : WithTop ℝ≥0) :
    let u := (min (r:WithTop ℝ≥0) b).untopA
    u ≤ r ∧ (u:WithTop ℝ≥0) ≤ b := by
  intro u
  have hu : (u : WithTop ℝ≥0) = min (r:WithTop ℝ≥0) b := by
    have hn := ((min_le_left (r:WithTop ℝ≥0) b).trans_lt (WithTop.coe_lt_top r)).ne
    unfold u
    rw [WithTop.untopA_eq_untop hn,WithTop.coe_untop]
  exact ⟨WithTop.coe_le_coe.mp (hu.trans_le (min_le_left ..)),hu.trans_le (min_le_right ..)⟩

omit m in
theorem stopped_bound {ω : Ω} (ha : 0 ≤ a) (hy : Continuous (fun r => Y r ω))
    (hm : Continuous (fun r => M r ω)) (h : Below Y M a c T ω) (τ : Ω → WithTop ℝ≥0) :
    0 ≤ stoppedProcess Y τ T ω ∧
    stoppedProcess Y τ T ω ≤ upper a c T (stoppedProcess M τ) ω := by
  let Z := fun r : ℝ => stoppedProcess Y τ r.toNNReal ω
  have hz : Continuous Z := (Grid.path_stop hy τ).comp continuous_real_toNNReal
  have hp (r : ℝ≥0) (hr : r ≤ T) : 0 ≤ stoppedProcess Y τ r ω :=
    (h _ ((slice r (τ ω)).1.trans hr)).1
  refine ⟨hp T le_rfl,?_⟩
  suffices hh : ∀ r ∈ Icc (0:ℝ) T, Z r ≤ c + stoppedProcess M τ r.toNNReal ω +
      a * ∫ x in Ioc 0 r, Z x by
    have hd := damp T.val_nonneg ha hz ((Grid.path_stop hm τ).comp continuous_real_toNNReal) hh
    change stoppedProcess Y τ (T:ℝ).toNNReal ω ≤ Real.exp (a*T) *
      (c + ∫ r in Ioc (0:ℝ) T, weight a r * stoppedProcess M τ r.toNNReal ω) +
      stoppedProcess M τ (T:ℝ).toNNReal ω at hd
    rw [Real.toNNReal_coe] at hd
    exact hd
  intro r hr
  let u := (min (r.toNNReal:WithTop ℝ≥0) (τ ω)).untopA
  obtain ⟨hu,hτ⟩ := slice r.toNNReal (τ ω)
  have hru : (u:ℝ) ≤ r := (NNReal.coe_le_coe.mpr hu).trans_eq (Real.coe_toNNReal r hr.1)
  refine (h u (NNReal.coe_le_coe.mp (hru.trans hr.2))).2.trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ha
  have he : (∫ x in Ioc (0:ℝ) u, Y x.toNNReal ω) = ∫ x in Ioc (0:ℝ) u, Z x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (stoppedProcess_eq_of_le
      ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)).trans hτ)).symm
  rw [he]
  apply setIntegral_mono_set (hz.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    _ (Eventually.of_forall (Ioc_subset_Ioc_right hru))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hp x.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hx.2.trans hr.2))

variable [IsProbabilityMeasure Q]

theorem estimate {τ : ℕ → Ω → WithTop ℝ≥0} (ht : IsLocalizingSequence F τ Q)
    (hm : ∀ n, Martingale (stoppedProcess M (τ n)) F Q)
    (hc : ∀ ω, Continuous fun r => M r ω) (hz : M 0 = 0) (ha : 0 ≤ a)
    (hy : ∀ᵐ ω ∂Q, Continuous (fun r => Y r ω) ∧ Below Y M a c T ω)
    (hY : AEStronglyMeasurable (Y T) Q) :
    Integrable (Y T) Q ∧ (∫ ω, Y T ω ∂Q) ≤ Real.exp (a*T) * c := by
  have hmean (n) := average (hm n) (fun ω => Grid.path_stop (hc ω) (τ n)) (by
    funext ω
    rw [stoppedProcess_eq_of_le (show ((0:ℝ≥0):WithTop ℝ≥0) ≤ τ n ω from bot_le),hz]) a c T
  apply fatou hY (fun n => (hmean n).1) (fun n => (hmean n).2)
  filter_upwards [ht.tendsto_top,hy] with ω hω hh
  have h n := stopped_bound ha hh.1 (hc ω) hh.2 (τ n)
  refine ⟨(hh.2 T le_rfl).1,fun n => (h n).1.trans (h n).2,?_⟩
  filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
  exact (stoppedProcess_eq_of_le hn.le).symm.trans_le (h n).2

end Mean
end Theory05.Walsh.Shift
