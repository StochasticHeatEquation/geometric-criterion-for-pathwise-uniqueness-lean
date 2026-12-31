import Actual.Family
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open scoped InnerProductSpace

theorem finite_approx (T : ℕ) (r d : ℝ) (hd : 0 < d) :
    ∃ (U : Submodule ℝ (H T)) (_ : FiniteDimensional ℝ U),
      LocalBound Uᗮ.starProjection r (ENNReal.ofReal d) := by
  let K := (Icc (0:ℝ≥0) T) ×ˢ Icc (-r) r
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,_,hf,hs⟩ := (hk.image (kernel_cont T)).finite_cover_balls hd
  let U := Submodule.span ℝ s
  have hu : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hf
  refine ⟨U,hu,fun x => ?_,?_⟩
  · rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Submodule.norm_starProjection_apply_le _ _)
  intro t ht x hx
  have hi : kernel T t x ∈ (Function.uncurry (kernel T)) '' K :=
    ⟨(t,x),⟨⟨bot_le,ht⟩,abs_le.mp hx⟩,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hi)
  have he : Uᗮ.starProjection y = 0 := by
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr
      (show y ∈ U from Submodule.subset_span hy),sub_self]
  have hle := Uᗮ.norm_starProjection_apply_le (kernel T t x - y)
  rw [map_sub,he,sub_zero,← dist_eq_norm] at hle
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hle.trans (Metric.mem_ball.mp hy').le)

open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

omit [∀ n, (Fn n).IsRightContinuous] in
theorem x_meas (n T : ℕ) : Measurable (X T (Vn n)) :=
  X_meas T (stage_pred ..) (stage_rep (D n) (L n) μ b (hp n) h.range)

theorem x_moment (hT : 0 < T) (hj : ∀ n, 2 ≤ j n)
    (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) (n : ℕ) :
    (∫⁻ ω, ‖X T (Vn n) ω‖ₑ ∂Pn n) ≤ bound T μ a γ C := by
  rw [lintegral_congr_ae (normP_eq T (stage_pred (D n) (L n) μ b (hp n) h.range)
    (stage_rep (D n) (L n) μ b (hp n) h.range))]
  exact uniform_norm (D n) (L n) μ b (hp n) h hT (hj n) hc (hs n)

theorem tight_projection (hT : 0 < T) (hj : ∀ n, 2 ≤ j n)
    (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) (U : Submodule ℝ (H T))
    [FiniteDimensional ℝ U] :
    TightRV Pn (fun n ω => U.starProjection (X T (Vn n) ω)) := by
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  let Y := fun n ω => U.orthogonalProjectionOnto (X T (Vn n) ω)
  have hy : TightRV Pn Y := by
    apply tight_of_moment (bound_fin T μ a γ C)
    · intro n
      have hm := x_meas D L μ b hp h n T
      exact ((U.orthogonalProjectionOnto.continuous.eNorm.measurable).comp hm).aemeasurable
    · intro n
      refine le_trans (lintegral_mono ?_) (x_moment D L μ b hp h hT hj hc hs n)
      intro ω
      dsimp only
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (U.norm_orthogonalProjectionOnto_apply_le _)
  exact hy.image (continuous_subtypeVal (p:=fun x => x ∈ U))

theorem tight_H (hT : 0 < T) (hj : ∀ n, 2 ≤ j n)
    (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n => X T (Vn n)) := by
  apply tight_approx
  intro d hd ε hε
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  have hd' := ENNReal.ofReal_pos.mpr hd
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp (residual_zero μ hT h hc he) _ (ENNReal.mul_pos hε.ne' hd'.ne'))).exists
  obtain ⟨U,hu,hU⟩ := finite_approx T r (1/r) (by positivity)
  refine ⟨_,tight_projection D L μ b hp h hT hj hc hs U,fun n => ?_⟩
  have hm' := (Uᗮ.starProjection.continuous.measurable.comp (x_meas D L μ b hp h n T)).eNorm
  have hi := projection_error (D n) (L n) μ b (hp n) h hT (hj n) hc (hs n) ENNReal.ofReal_ne_top hU
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm'.aemeasurable hd'.ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hd'.ne' ENNReal.ofReal_ne_top).mpr (hi.trans hb)))
  intro ω hw
  change ENNReal.ofReal d ≤ ‖Uᗮ.starProjection (X T (Vn n) ω)‖ₑ
  rw [Submodule.starProjection_orthogonal_val,← ofReal_norm,← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hw)

end SHEClosed.Actual.Tight
