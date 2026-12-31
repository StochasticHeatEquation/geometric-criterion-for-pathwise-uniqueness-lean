import Unified.Theory05.MeanBackward

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}


def heatBC (f : ℝ →ᵇ ℝ) (r : ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (heat f r) ((heat_cont f).comp (continuous_const.prodMk continuous_id))
    ‖f‖ (heat_bound f r)

theorem heat_meas (hp : ∀ x, 0 ≤ f x) (r : ℝ) :
    Measurable (fun ν : FiniteMeasure ℝ => pair ν (heat f r)) := by
  have hh : Measurable (heat f r) := (heatBC f r).continuous.measurable
  have hl := (Measure.measurable_lintegral hh.ennreal_ofReal).comp
    (show Measurable (fun ν : FiniteMeasure ℝ => (ν:Measure ℝ)) from measurable_subtypeVal)
  convert hl.ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => integral_nonneg fun _ => hp _) hh.aestronglyMeasurable

theorem fixed_pair (U : ℝ → Ω → FiniteMeasure ℝ)
    (hu : ∀ ω, Continuous fun r => U r ω) (hm : ∀ r, Measurable (U r))
    (b : ℝ → ℝ) (hb : Measurable fun ν : FiniteMeasure ℝ => pair ν b)
    (bc : ℝ →ᵇ ℝ) (he : ⇑bc = b) :
    Measurable (fun p : ℝ × Ω => pair (U p.1 p.2) b) := by
  have hc : Continuous (fun ν : FiniteMeasure ℝ => ∫ x, b x ∂ν) := by
    rw [← he]
    exact FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id bc
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun r ω => pair (U r ω) b)
    (fun ω => hc.comp (hu ω)) (fun r => hb.comp (hm r))

theorem eval_time (g : ℝ → ℝ × Ω → ℝ)
    (hc : ∀ p, Continuous fun r => g r p) (hm : ∀ r, Measurable (g r)) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => g ((T:ℝ)-p.1) p) := by
  have h : Measurable (fun p : ℝ × Ω => ((T:ℝ)-p.1,p)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_id
  exact (measurable_uncurry_of_continuous_of_measurable (u := g) hc hm).comp h


theorem joint_pair (hp : ∀ x, 0 ≤ f x) (U : ℝ → Ω → FiniteMeasure ℝ)
    (hu : ∀ ω, Continuous fun r => U r ω) (hm : ∀ r, Measurable (U r)) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => pair (U p.1 p.2) (heat f ((T:ℝ)-p.1))) := by
  exact eval_time (fun s p => pair (U p.1 p.2) (heat f s))
    (fun p => pair_heat_cont (U p.1 p.2) f)
    (fun s => fixed_pair U hu hm (heat f s) (heat_meas hp s) (heatBC f s) rfl) T

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  (sol : Gaussian.Solution W γ μ X u)

set_option maxHeartbeats 650000 in
theorem time_read (hf : Integrable f) (hp : ∀ x, 0 ≤ f x) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T),
      flow sol T f r.toNNReal ω = pair (X r.toNNReal ω) (heat f ((T:ℝ)-r)) := by
  classical
  obtain ⟨B,hs,hb,h0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (sol.paths.gaussian rfl))
  let U := fun (r : ℝ) (ω : Ω) => if ω ∈ B then μ else X r.toNNReal ω
  have hu : ∀ ω, Continuous fun r => U r ω := by
    · intro ω
      by_cases h : ω ∈ B
      · simp only [U,ite_eq_left h]; exact continuous_const
      have hx : Continuous (fun t => X t ω) := by
        by_contra hn
        exact h (hs hn)
      simp only [U,ite_eq_right h]
      exact hx.comp continuous_real_toNNReal
  have hm : ∀ r, Measurable (U r) := fun _ => Measurable.ite hb measurable_const sol.paths.adapted.measurable
  have hy : Measurable (Function.uncurry (fun r : ℝ => flow sol T f r.toNNReal)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (flow_cont sol T f ω).comp continuous_real_toNNReal)
      (fun r => measurable_const.add ((sol.noise_adapted (backward_good T T f) _).mono
        (F.le _) le_rfl))
  have hh : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T),
      flow sol T f r.toNNReal ω = pair (U r ω) (heat f ((T:ℝ)-r)) := by
    apply (Measure.ae_ae_comm ?_).mp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,
        read_back sol hf (Real.toNNReal_le_iff_le_coe.mpr hr.2)] with ω ho he
      simpa only [U,ite_eq_right ho,Real.coe_toNNReal r hr.1.le] using he
    exact measurableSet_eq_fun hy (joint_pair hp U hu hm T)
  filter_upwards [hh,measure_eq_zero_iff_ae_notMem.mp h0] with ω h ho
  filter_upwards [h] with r hr
  exact hr.trans (by rw [show U r ω = X r.toNNReal ω from ite_eq_right ho])

end Mean
end Theory05.Walsh.Shift
