import Unified.Theory05.MeanJoint

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}

abbrev test (γ : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) :=
  Gaussian.integrand γ u (backward T T f)

variable {A : ℝ → ℝ} {K : ℝ} {δ : ℝ≥0}

omit m in
theorem point_bound (hA : ∀ x, |A x| ≤ K) (hd : 0 < δ) (ht : T ≤ δ)
    (hf : ∀ x, 0 ≤ f x) (u : Paths.Field Ω) (γ N : ℝ) (ω : Ω)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) T) (x : ℝ) :
    Real.sqrt 2 * (readAt (test γ u T f) ω (r,x) * readAt (kernel A u γ N δ) ω (r,x)) ≤
      K / (δ:ℝ) * (heat f ((T:ℝ)-r) x * (u r.toNNReal ω x:ℝ)) := by
  have hs : r.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hr.1,Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hb : backward T T f (r.toNNReal,x) = heat f ((T:ℝ)-r) x := by
    simp only [backward,onTime,indicator_of_mem hs,Real.coe_toNNReal _ hr.1.le]
  have hh : 0 ≤ heat f ((T:ℝ)-r) x := integral_nonneg fun _ => hf _
  have hδ : 0 < (δ:ℝ) := NNReal.coe_pos.mpr hd
  have hp : 0 ≤ K := (abs_nonneg _).trans (hA x)
  have hz : 0 ≤ (u r.toNNReal ω x:ℝ) := (u r.toNNReal ω x).2
  simp only [test,readAt,Gaussian.integrand,hb]
  rw [show ∀ p q v : ℝ, Real.sqrt 2 * (p*q*v) = p * (Real.sqrt 2*q*v) by intros; ring,
    Walsh.drift A u γ N δ _ ⟨hs.1,hs.2.trans ht⟩]
  split
  · calc
      _ = A x / (δ:ℝ) * (heat f ((T:ℝ)-r) x * (u r.toNNReal ω x:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((le_abs_self _).trans (hA x)) hδ.le) (mul_nonneg hh hz)
  · rw [mul_zero]
    exact mul_nonneg (div_nonneg hp hδ.le) (mul_nonneg hh hz)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  (sol : Gaussian.Solution W γ μ X u)

theorem drift_bound (hA : ∀ x, |A x| ≤ K) (hd : 0 < δ) (ht : T ≤ δ)
    (hf : Integrable f) (hp : ∀ x, 0 ≤ f x) (N : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      Integrable (fun z => readAt (test γ u T f) ω z * readAt (kernel A u γ N δ) ω z) (slab t) →
      Real.sqrt 2 * cov (test γ u T f) (kernel A u γ N δ) t ω ≤
        K / (δ:ℝ) * ∫ r in Ioc (0:ℝ) t, flow sol T f r.toNNReal ω := by
  filter_upwards [time_read sol hf hp T,current_density sol.paths T,current_pair sol.paths T]
    with ω he hdens hpair t ht' hi
  let g := fun z => readAt (test γ u T f) ω z * readAt (kernel A u γ N δ) ω z
  have hg : Integrable g ((volume.restrict (Ioc (0:ℝ) t)).prod volume) := hi
  have hy : Continuous (fun r : ℝ => flow sol T f r.toNNReal ω) :=
    (flow_cont sol T f ω).comp continuous_real_toNNReal
  have hy' : IntegrableOn (fun r : ℝ => flow sol T f r.toNNReal ω) (Ioc 0 (t:ℝ)) :=
    hy.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change Real.sqrt 2 * (∫ z, g z ∂((volume.restrict (Ioc (0:ℝ) t)).prod volume)) ≤ _
  rw [integral_prod _ hg,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hg.integral_prod_left.const_mul _) (hy'.const_mul _)
  have hsub : Ioc (0:ℝ) t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht')
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hg.prod_right_ae,
      ae_restrict_of_ae_restrict_of_subset hsub he,ae_restrict_of_ae_restrict_of_subset hsub hdens,
      ae_restrict_of_ae_restrict_of_subset hsub hpair] with r hr hgi h1 h2 h3
  let b := heat f ((T:ℝ)-r)
  have hu : Measurable (u r.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := sol.paths.predictable
    exact hm.comp ((measurable_const (a := (r.toNNReal,ω))).prodMk measurable_id)
  have hbi : Integrable b (X r.toNNReal ω : Measure ℝ) := (heatBC f ((T:ℝ)-r)).integrable (μ := (X r.toNNReal ω : Measure ℝ))
  rw [h2,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hu] at hbi
  have hbu : Integrable (fun x => b x * (u r.toNNReal ω x:ℝ)) := by
    simpa only [NNReal.smul_def,smul_eq_mul,mul_comm] using hbi
  rw [h1,h3,← integral_const_mul,← integral_const_mul]
  exact integral_mono (hgi.const_mul _) (hbu.const_mul _) (fun x =>
    point_bound hA hd ht hp u γ N ω (hsub hr) x)

end Mean
end Theory05.Walsh.Shift
