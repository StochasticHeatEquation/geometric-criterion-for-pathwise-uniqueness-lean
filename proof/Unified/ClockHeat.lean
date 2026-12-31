import Unified.ClockCutoff

open MeasureTheory Filter Set TopologicalSpace Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock

/-- Approximate every time strictly from the left by countably valued reads.
No measurability of a chosen path into a path space is required. -/
theorem measurable_left_read {Y : Trajectory} (hy : IsCadlag Y)
    {g : FiniteMeasure ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun s : ℝ => g (Y.leftLim s.toNNReal)) := by
  classical
  let p (k n : ℕ) (s : ℝ) := denseSeq ℝ n ∈ Ioo (s - 1/((k:ℝ)+1)) s
  have hex (k : ℕ) (s : ℝ) : ∃ n, p k n s :=
    (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (sub_lt_self _ (by positivity)))
  let q (k : ℕ) (s : ℝ) := denseSeq ℝ (Nat.find (hex k s))
  have hq (k : ℕ) (s : ℝ) : q k s ∈ Ioo (s - 1/((k:ℝ)+1)) s := Nat.find_spec (hex k s)
  have hm (k : ℕ) : Measurable (fun s : ℝ => g (Y (q k s).toNNReal)) := by
    apply Measurable.find (f := fun n _ => g (Y (denseSeq ℝ n).toNNReal))
      (p := p k) (fun _ => measurable_const) _ (hex k)
    intro n
    exact (measurableSet_lt (measurable_id.sub measurable_const) measurable_const).inter
      (measurableSet_lt measurable_const measurable_id)
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro s
  rcases lt_or_ge 0 s with hs|hs
  · have ht : Tendsto (fun k => q k s) atTop (𝓝 s) := by
      have hl : Tendsto (fun k : ℕ => s - 1/((k:ℝ)+1)) atTop (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun k => (hq k s).1.le) (fun k => (hq k s).2.le)
    have hn : Tendsto (fun k => (q k s).toNNReal) atTop (𝓝[<] s.toNNReal) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto s).comp ht,
        .of_forall fun k => (Real.toNNReal_lt_toNNReal_iff hs).mpr (hq k s).2⟩
    exact (hg.tendsto _).comp ((hy.tendsto_nhdsLT_leftLim _).comp hn)
  · have hx (k : ℕ) := Real.toNNReal_of_nonpos ((hq k s).2.le.trans hs)
    simp only [Real.toNNReal_of_nonpos hs, hx, leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
    exact tendsto_const_nhds

/-- Pathwise integrability of the signed heat drift, even without stopping. -/
theorem heat_integrable {Y : Trajectory} (hy : IsCadlag Y) (R : ℕ) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ => (1/2:ℝ) * laplace R (Y.leftLim s.toNNReal) *
      (∫ y, deriv (deriv (test R)) y ∂FiniteMeasure.toMeasure (Y.leftLim s.toNNReal)))
      (Ioc (0 : ℝ) (T:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := test_second_bound
  obtain ⟨L,hL⟩ := below_some_level hy T
  have htest : ∀ y, ‖test R y‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg (test_nonneg R y)]
    exact bump.le_one
  have hcont : Continuous (laplace R) := by
    let f := BoundedContinuousFunction.ofNormedAddCommGroup (test R)
      (test_smooth R).1.continuous 1 htest
    exact (FiniteMeasure.continuous_integral f).neg.rexp
  have hder : Continuous (deriv (deriv (test R))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (test_smooth R).1).2).2.continuous
  let d := BoundedContinuousFunction.ofNormedAddCommGroup _ hder _ (hb R)
  have hd := measurable_left_read hy (FiniteMeasure.continuous_integral d)
  have hm := (measurable_const (a := (1/2:ℝ))).mul (measurable_left_read hy hcont)
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hm.mul hd).aestronglyMeasurable
    (1/2 * (C / ((R:ℝ)+1)^2 * L)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hmass := left_mass_le hy (Real.toNNReal_pos.mpr hs.1)
    ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans_eq (massStop_eq hL).symm)
  rw [mul_assoc, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    Real.norm_of_nonneg (show 0 ≤ laplace R (Y.leftLim s.toNNReal) from (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_of_le_one_left (norm_nonneg _) (laplace_le_one _ _)).trans
    ((pairing_bound (hb R) _).trans (mul_le_mul_of_nonneg_left hmass (by positivity)))

end Unified.Clock
