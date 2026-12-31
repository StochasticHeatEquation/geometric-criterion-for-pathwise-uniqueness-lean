import TriHeatEntry

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open scoped InnerProductSpace

theorem restrictH_contract (T : ℕ) (x : Conv.Space) : ‖restrictH T x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (restrictH_ae T x)]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (le_plane T))

def stripMap (T : ℕ) : Conv.Space →L[ℝ] H T where
  toFun := restrictH T
  map_add' := by
    intro x y
    apply Lp.ext
    exact (restrictH_ae T _).trans (((Lp.coeFn_add x y).filter_mono
      (ae_mono (le_plane T))).trans (((restrictH_ae T x).add (restrictH_ae T y)).symm.trans
      (Lp.coeFn_add _ _).symm))
  map_smul' := by
    intro r x
    apply Lp.ext
    exact (restrictH_ae T _).trans (((Lp.coeFn_smul r x).filter_mono
      (ae_mono (le_plane T))).trans (((restrictH_ae T x).const_smul r).symm.trans
      (Lp.coeFn_smul _ _).symm))
  cont := continuous_restrictH T

variable {A : ℕ → H T →L[ℝ] H T}

theorem on_finite (bound : ∀ n, ‖A n‖ ≤ 1)
    (strong : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 0))
    (U : Submodule ℝ Conv.Space) [FiniteDimensional ℝ U] :
    Tendsto (fun n => ‖(A n).comp ((stripMap T).comp U.subtypeL)‖) atTop (𝓝 0) := by
  let := FiniteDimensional.proper ℝ U
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := div_pos hε (show (0:ℝ) < 4 by norm_num)
  obtain ⟨D,_,hf,hD⟩ := (isCompact_sphere (0:U) 1).finite_cover_balls he
  have hnet : ∀ᶠ n in atTop, ∀ y ∈ D, ‖A n (stripMap T (y : Conv.Space))‖ < ε/4 := by
    refine hf.eventually_all.mpr fun y _ => ?_
    simpa using Metric.tendsto_nhds.mp (strong (stripMap T y)) _ he
  filter_upwards [hnet] with n hn
  rw [dist_zero_right]
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg ((A n).comp ((stripMap T).comp U.subtypeL)))]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (C:=ε/2)
    (by positivity) ?_) (by linarith)
  intro x hx
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hD (show x ∈ Metric.sphere (0:U) 1 by
    simpa [Metric.mem_sphere] using hx))
  rw [Metric.mem_ball,dist_eq_norm] at hm
  change ‖A n (stripMap T (x : Conv.Space))‖ ≤ _
  have hh : ‖A n (stripMap T (x : Conv.Space)) - A n (stripMap T (y : Conv.Space))‖ < ε/4 := by
    rw [← map_sub,← map_sub]
    refine lt_of_le_of_lt ((A n).le_of_opNorm_le (bound n) _) ?_
    rw [one_mul]
    exact lt_of_le_of_lt (restrictH_contract _ _) hm
  linarith [norm_sub_norm_le (A n (stripMap T (x : Conv.Space)))
    (A n (stripMap T (y : Conv.Space))),hn y hy]

theorem split_norm (A : H T →L[ℝ] H T) (ha : ‖A‖ ≤ 1)
    (U : Submodule ℝ Conv.Space) [FiniteDimensional ℝ U] (x : Conv.Space) :
    ‖A (initial T ν + restrictH T x)‖ₑ ≤ ‖A (initial T ν)‖ₑ +
      (ENNReal.ofReal ‖A.comp ((stripMap T).comp U.subtypeL)‖ * ‖x‖ₑ +
      ‖Uᗮ.starProjection x‖ₑ) := by
  simp only [← ofReal_norm]
  erw [← ENNReal.ofReal_mul (norm_nonneg (A.comp ((stripMap T).comp U.subtypeL))),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [map_add]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  change ‖A (stripMap T x)‖ ≤ _
  conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K:=U) x,
    map_add,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((A.comp ((stripMap T).comp U.subtypeL)).le_opNorm
      (U.orthogonalProjectionOnto x)).trans
      (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) (norm_nonneg _))
  · refine (A.le_of_opNorm_le ha _).trans ?_
    rw [one_mul]
    exact restrictH_contract _ _

/-- Strong convergence of contractions on the prescribed strip yields uniform
decay of first moments along every stage. The heat start is handled separately. -/
theorem strip_residual (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (bound : ∀ n, ‖A n‖ ≤ 1)
    (strong : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ i, ∫⁻ ω, ‖A n (X T (V i) ω)‖ₑ ∂P) atTop (𝓝 0) := by
  choose J j using fun i => (q i).solves T
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨U,hU,hu⟩ := project_noise s q j (ε/2) (ENNReal.half_pos hε.ne')
  let r := fun n => ENNReal.ofReal ‖(A n).comp ((stripMap T).comp U.subtypeL)‖
  let C := rate T a * ceiling T a γ μ ν
  have hc : C ≠ ∞ := ENNReal.mul_ne_top (rate_fin T a) (ceiling_fin h T μ ν)
  have hi : Tendsto (fun n => ‖A n (initial T ν)‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,← ofReal_norm,norm_zero,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (strong (initial T ν)).norm
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (on_finite bound strong U)
  have hl : Tendsto (fun n => ‖A n (initial T ν)‖ₑ + r n * C) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using hi.add
      (ENNReal.Tendsto.mul_const (b:=C) hr (.inr hc))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hl (ε/2) (ENNReal.half_pos hε.ne')] with n hn
  apply iSup_le
  intro i
  have hj : Measurable (J i T) := ((ClockRoot.adapted (j i).stochastic) T).mono
    (F.le T) le_rfl
  calc
    _ ≤ ∫⁻ ω, ‖A n (initial T ν)‖ₑ +
        (r n * ‖J i T ω‖ₑ + ‖Uᗮ.starProjection (J i T ω)‖ₑ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [rep_eq (Group02.RegDensity.pred s) (q i) (Nat.succ_pos i) (j i)] with ω e
      rw [e]
      exact split_norm _ (bound n) _ _
    _ ≤ ε/2 + ε/2 := by
      rw [lintegral_add_left measurable_const,
        lintegral_add_left (hj.eNorm.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const,measure_univ,mul_one,← add_assoc]
      exact add_le_add ((add_le_add le_rfl
        (mul_le_mul_right (noise_bound s (Nat.succ_pos i) (q i).predictable (j i)) _)).trans hn)
        (hu i)
    _ = ε := ENNReal.add_halves _

theorem triangular_projection_residual (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (W : ℕ → Submodule ℝ (H T)) [∀ n, FiniteDimensional ℝ (W n)]
    (strong : ∀ x, Tendsto (fun n => (W n).starProjection x) atTop (𝓝 x)) :
    Tendsto (fun n => ⨆ i, ∫⁻ ω, ‖X T (V i) ω - (W n).starProjection (X T (V i) ω)‖ₑ ∂P)
      atTop (𝓝 0) := by
  have hs : ∀ x, Tendsto (fun n => (W n)ᗮ.starProjection x) atTop (𝓝 0) := by
    intro x
    simpa only [Submodule.starProjection_orthogonal_val,sub_self] using
      (tendsto_const_nhds (x:=x)).sub (strong x)
  simpa only [Submodule.starProjection_orthogonal_val] using
    strip_residual s q (fun n => (W n)ᗮ.starProjection_norm_le) hs

end SHEUnified.TriHeat
end
