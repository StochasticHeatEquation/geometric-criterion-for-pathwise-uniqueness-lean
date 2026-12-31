import Unified.Local16.LogPaths

/-! Pathwise formula for the jumps of the actual compensated martingale. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_actual [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    ∀ᵐ ω ∂Q,
      IsCadlag (fun t => L t ω) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T →
        L t ω - Function.leftLim (fun r => L r ω) t =
        log (Z t ω) - Function.leftLim (fun r => log (Z r ω)) t) ∧
      (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        L p.1 ω - Function.leftLim (fun r => L r ω) p.1 =
          log (1 + p.2.2 * R ω p.1 p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        L t ω = Function.leftLim (fun r => L r ω) t) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim (fun r => L r ω) t ≤ L t ω := by
  intro R Z Q L
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hm : Measurable (powerRate a R) :=
    (rate_predictable a (relative_driver_pred ha hx hy)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl
  filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias hA hξ hγ hx hy hu ho hd he T,
    (ratio_paths hx hy d).filter_mono hac.ae_le,
    log_mass_jumps hA hξ hγ hx hy hu ho hd he T] with ω hb hf hc hj
  obtain ⟨b,hb,hl⟩ := hb
  have hg := log_cadlag (T := T) hc (div_pos hb hd)
    (fun r hr => div_le_div_of_nonneg_right (hl r hr).1 hd.le)
  have hk : Continuous (fun r => c₁ a * (amplitudeClock a R 0 (min r T) ω).toReal) :=
    continuous_const.mul (cum_continuous (T := T) (f := fun r => powerRate a R (r,ω))
      (hm.comp measurable_prodMk_right) hf.1)
  have hu' (t : ℝ≥0) (ht : 0 < t) (hT : t ≤ T) :=
    drift_jumps (L := fun r => log (Z r ω))
      (K := fun r => c₁ a * (amplitudeClock a R 0 r ω).toReal) hg hk ht hT
  exact ⟨hg.sub hk.isCadlag,hu',
    fun p hp ht hT => (hu' _ ht hT).trans (hj.2.1 p hp ht hT),
    fun t ht hT h => sub_eq_zero.mp ((hu' t ht hT).trans (sub_eq_zero.mpr (hj.2.2.1 t ht hT h))),
    fun t ht hT => sub_nonneg.mp ((sub_nonneg.mpr (hj.2.2.2 t ht hT)).trans_eq
      (hu' t ht hT).symm)⟩

end Unified.Local16
