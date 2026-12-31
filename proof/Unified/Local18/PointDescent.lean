import Unified.Local18.RealUpper

/-!
Upgrade almost-everywhere spatial bounds for a strict descent to a
prescribed point, for one fixed positive horizon. The backward limit
itself is never asserted to coincide with the continuous reading there.
-/
noncomputable section
open MeasureTheory Set Filter Topology Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

theorem point_descent {P : Measure FM} [IsProbabilityMeasure P] {W B : ℝ → ℝ}
    (cw : Continuous W) (cb : Continuous B) (hb : ∀ x, 0 ≤ B x)
    (bound : ∀ᵐ x ∂(volume : Measure ℝ), P.real {η | (readProfile η x : ℝ) < W x / 2} ≤ B x)
    (x : ℝ) :
    P.real {η | (readProfile η x : ℝ) < W x / 2} ≤ B x := by
  let E (y : ℝ) := {η : FM | (readProfile η y : ℝ) < W y / 2}
  have m (y : ℝ) : MeasurableSet (E y) :=
    measurableSet_lt (profile_joint.comp (measurable_id.prodMk measurable_const)) measurable_const
  let f (y : ℝ) := (E y).indicator (fun _ => (1 : ℝ≥0∞))
  have mf (y : ℝ) : Measurable (f y) := measurable_const.indicator (m y)
  have int (y : ℝ) : (∫⁻ η, f y η ∂P) = P (E y) := by
    unfold f
    rw [lintegral_indicator (m y), setLIntegral_const, one_mul]
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae bound x)
  have lim : Tendsto (fun n => ENNReal.ofReal (B (s n))) atTop (𝓝 (ENNReal.ofReal (B x))) :=
    ((ENNReal.continuous_ofReal.comp cb).tendsto x).comp ht
  apply ENNReal.toReal_le_of_le_ofReal (hb x)
  change P (E x) ≤ _
  rw [← int x]
  refine (lintegral_mono ?_).trans ((lintegral_liminf_le (u := atTop)
    (fun n => mf (s n))).trans ?_)
  · intro η
    by_cases h : η ∈ E x
    · have c : Continuous (fun y => (readProfile η y : ℝ)) :=
        NNReal.continuous_coe.comp (recoveredProfile η).continuous
      have ev : ∀ᶠ n in atTop, η ∈ E (s n) :=
        ((c.tendsto x).comp ht).eventually_lt (((cw.div_const 2).tendsto x).comp ht) h
      have t : Tendsto (fun n => f (s n) η) atTop (𝓝 (f x η)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [ev] with n hn
        simp [f, h, hn]
      exact t.liminf_eq.ge
    simp [f, h]
  refine le_trans (liminf_le_liminf ?_) lim.liminf_eq.le
  apply Eventually.of_forall
  intro n
  have e := ENNReal.ofReal_le_ofReal (show P.real (E (s n)) ≤ B (s n) from hs n)
  rw [ofReal_measureReal] at e
  exact (int (s n)).trans_le e

/-- At each prescribed x of positive mean the zero event is included in
strict descent. The normalization a may for example be t^k. -/
theorem fixed_point_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → FM} {G : Ω → ℝ → ℝ≥0} {μ : FM}
    {t γ a c D : ℝ} (ht : 0 < t) (hg : γ < 1) (hd : 0 ≤ D)
    (mx : Measurable X) (reg : ∀ᵐ η ∂P.map X, η ∈ regularMeasures)
    (mg : Measurable (Function.uncurry G))
    (gr : ∀ᵐ w ∂P, (X w : Measure ℝ) = Paths.densityMeasure (G w))
    (bridge : ∀ y, P.real {w | (G w y : ℝ) ≤ HeatStart.evolve μ t y / 2} ≤
      D * Real.exp (-c * (HeatStart.evolve μ t y / a) ^ (1 - γ)))
    (x : ℝ) (hx : 0 < HeatStart.evolve μ t x) :
    (P.map X).real {η | readProfile η x = 0} ≤
      D * Real.exp (-c * (HeatStart.evolve μ t x / a) ^ (1 - γ)) := by
  let W := HeatStart.evolve μ t
  let B := fun y => D * Real.exp (-c * (W y / a) ^ (1 - γ))
  have cw : Continuous W := (Mild.evolve_bounded μ ht).1
  have cb : Continuous B := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((Real.continuous_rpow_const (sub_pos.mpr hg).le).comp (cw.div_const a))))
  have h := transfer_descent (v := readProfile) (W := W) (F := B)
    mx profile_joint mg (reg.mono fun η h => ⟨(recoveredProfile η).continuous, recover_spec h⟩)
    gr bridge
  have := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P)
  refine le_trans (measureReal_mono ?_) (point_descent cw cb (fun _ =>
    mul_nonneg hd (Real.exp_pos _).le) h x)
  intro η hη
  change readProfile η x = 0 at hη
  change (readProfile η x : ℝ) < W x / 2
  rw [hη, NNReal.coe_zero]
  exact half_pos hx

end Unified.Local18
