import BandDescent

/- One-sided regularity of the actual backward heat martingales. Use a
single pathwise accuracy event from UCP on a compact interval. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F} {γ h k : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [F.IsRightContinuous] in
theorem compensatedNoDown {g : Ω × Point → ℝ}
    (hi : Compensated D g I) (hg : ∀ z, 0 ≤ g z) (T : ℝ≥0) :
    ∀ᵐ w ∂P, noDown T (fun t => I t w) := by
  let A (n : ℕ) (t : ℝ≥0) (w : Ω) := primitive a (D.N w) (fun p => g (w,p)) n t
  obtain ⟨j,_,ha⟩ := ucp_subsequence (P:=P) (T:=T) (f:=A) (g:=I) (hi.isIntegral T)
  filter_upwards [ha,D.finite_on_exhaustion] with w hw hf
  intro t ht c hc
  let e := (c - I t w)/4
  have pe : 0 < e := by unfold e; linarith
  have htend : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,hne⟩ := (hw.and (htend.eventually (gt_mem_nhds pe))).exists
  have hm : Measurable (fun p => g (w,p)) := hi.predictable.measurable.comp measurable_prodMk_left
  have fj : D.N w (exhaustion a (j n)).carrier ≠ ∞ := (hf _).ne
  have jp := primitive_jump fj hm t
  have ge : -(1/2:ℝ)^n < ∫ p in (exhaustion a (j n)).carrier ∩ {p : Point | p.1 = t},
      clipMark (j n) (g (w,p)) ∂D.N w :=
    lt_of_lt_of_le (neg_lt_zero.mpr (by positivity))
      (integral_nonneg fun _ => clipMark_nonneg _ (hg _))
  filter_upwards [jp.eventually (lt_mem_nhds ge),self_mem_nhdsWithin] with s hs hst
  change -(1/2:ℝ)^n < A (j n) t w - A (j n) s w at hs
  have u := (abs_le.mp (hn t ht)).2
  have v := (abs_le.mp (hn s ((show s < t from hst).le.trans ht))).1
  change (1/2:ℝ)^n < (c-I t w)/4 at hne
  linarith

noncomputable def heatTrace (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (h k x : ℝ) (T : ℝ≥0) : Prop :=
  ∃ H : ℝ≥0 → Ω → ℝ, Adapted F H ∧
    (∀ᵐ w ∂P, IsRightContinuous (fun t => H t w) ∧ noDown T (fun t => H t w) ∧
      H 0 w = h^(-k) * HeatStart.evolve μ h x) ∧
    ∀ s ≤ T, H s =ᵐ[P] fun w => h^(-k) * HeatStart.evolve (X s w) (h-s) x

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem scaledTrace {x : ℝ} (ht : (T:ℝ) < h)
    (tr : Trace P F μ X h.toNNReal x I)
    (nd : ∀ᵐ w ∂P, noDown T (fun t => I t w)) (k : ℝ) :
    heatTrace P F μ X h k x T := by
  have ph := (NNReal.coe_nonneg T).trans_lt ht
  have pk : 0 < h^(-k) := by positivity
  let z := HeatStart.evolve μ h x
  refine ⟨fun t w => h^(-k)*(z+I t w),fun t => ((tr.adapted t).const_add z).const_mul _,?_,?_⟩
  · filter_upwards [nd,tr.zero] with w hw h0
    refine ⟨fun s => continuousWithinAt_const.mul (continuousWithinAt_const.add
      ((tr.cadlag w).isRightContinuous s)),?_,by simp [h0,z]⟩
    intro t ts c hc
    have cp := (lt_div_iff₀' pk).mpr hc
    exact (hw t ts _ (lt_sub_iff_add_lt'.mpr cp)).mono fun s hs =>
      (lt_div_iff₀' pk).mp (lt_sub_iff_add_lt'.mp hs)
  · intro s hs
    have lt : s < h.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr
      ((NNReal.coe_le_coe.mpr hs).trans_lt ht)
    filter_upwards [tr.heat s lt] with w hw
    unfold back at hw
    rw [Real.coe_toNNReal h ph.le] at hw
    rw [hw]

theorem whiteHeatTrace (sol : Gaussian.WeakSolution W γ μ X u) (ht : (T:ℝ) < h) (k x : ℝ) :
    heatTrace P F μ X h k x T := by
  have ph := Real.toNNReal_pos.mpr ((NNReal.coe_nonneg T).trans_lt ht)
  obtain ⟨M,tr,hp,hl,eq⟩ := gaussian_trace sol ph x
  apply scaledTrace ht tr _ k
  filter_upwards [eq] with w hw
  have cc : Continuous (fun t => M t w) := by
    simp_rw [hw]
    exact continuous_const.mul ((localIntegral_spec W hp hl).1.1 w)
  exact fun t _ _ hc => cc.continuousWithinAt.eventually (gt_mem_nhds hc)

theorem jumpHeatTrace (sol : LocalWeakSolution D γ μ X u) (ht : (T:ℝ) < h) (k x : ℝ) :
    heatTrace P F μ X h k x T := by
  have ph := Real.toNNReal_pos.mpr ((NNReal.coe_nonneg T).trans_lt ht)
  obtain ⟨M,tr,hi⟩ := stable_trace sol ph x
  apply scaledTrace ht tr _ k
  apply compensatedNoDown hi
  intro z
  unfold timeMarkField SHEClosed.Actual.terminal Mild.onTime MildKernel.φ
  exact mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => heatKernel_nonneg _ _) _)
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right _ _)

end CriticalGeometry
