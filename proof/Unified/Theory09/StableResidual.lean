import Unified.Theory09.Cost

open MeasureTheory Filter Set Unified.Stable SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Index} {D : MarkedPRM ι P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f : ℝ → ℝ}

theorem mark_spent (ι : Index) (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hf : Measurable f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B)
    (ω : Ω) (r : ℝ≥0) :
    spent ι (fun z => markField γ u f z.1 z.2) ω r ≤
      BridgeScale.C ι * (ENNReal.ofReal B ^ ι.val * pathEnergy (rootRate u (ι.val*γ)) r ω) := by
  have hι := (zero_lt_one.trans ι.property.1).le
  have hB := ENNReal.rpow_lt_top_of_nonneg hι (ENNReal.ofReal_ne_top (r := B))
  unfold markField
  rw [spent_amplitude (H := fun w s y => f y * (u s w y : ℝ)^γ) ι ω r
    (markField_measurable hu γ hf ω),pathEnergy_power hu (mul_nonneg hι hγ),
    Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable,
    Clock.time_comap, ← lintegral_const_mul' _ _ hB.ne]
  apply mul_le_mul_right
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hB.ne]
  apply lintegral_mono
  intro y
  simp only [Clock.power,Real.toNNReal_coe,Real.eNorm_eq_ofReal_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hγ,ENNReal.ofReal_coe_nnreal,
    ENNReal.mul_rpow_of_nonneg _ _ hι,← ENNReal.rpow_mul,mul_comm γ ι.val]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (by simpa [Real.norm_eq_abs] using hb y)) hι) zero_le

theorem mark_clock_bounded (ι : Index) (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hf : Measurable f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) {n : ℕ} {θ : Ω → ℝ≥0}
    (hle : ∀ ω, (θ ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (ι.val*γ)) n ω) :
    (∫⁻ ω, spent ι (fun z => markField γ u f z.1 z.2) ω (θ ω) ∂P) < ∞ := by
  let b := ENNReal.ofReal B ^ ι.val
  have hb : b < ∞ := ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans ι.property.1).le
    ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => BridgeScale.C ι * (b * n)) ?_) ?_
  · intro ω
    exact (mark_spent ι hu hγ hf hB ω (θ ω)).trans
      (mul_le_mul_right (mul_le_mul_right (pathEnergy_le ω (hle ω)) _) _)
  · rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (BridgeScale.C_lt_top ι)
      (ENNReal.mul_lt_top hb (ENNReal.natCast_lt_top n))

theorem mark_clock (ι : Index) (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hf : Gaussian.IsTest f) {n : ℕ} {θ : Ω → ℝ≥0}
    (hle : ∀ ω, (θ ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (ι.val*γ)) n ω) :
    (∫⁻ ω, spent ι (fun z => markField γ u f z.1 z.2) ω (θ ω) ∂P) < ∞ := by
  obtain ⟨_,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact mark_clock_bounded ι hu hγ hf.1.continuous.measurable hB hle

/-- The actual stable weak equation, stopped at the common shape cutoff,
has an integrable centered residual, without a global second moment. -/
theorem stable_centered [F.IsRightContinuous] [F.IsComplete P]
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (n : ℕ) (T t : ℝ≥0)
    (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a (ι.val*γ) n T t
    Integrable (stoppedProcess (residual μ X f) σ t) P ∧
    (∫ ω, stoppedProcess (residual μ X f) σ t ω ∂P) = 0 := by
  intro σ
  have ht (ω : Ω) : σ ω ≤ t := min_le_left ..
  have hfin (ω : Ω) : σ ω ≠ ⊤ := ((ht ω).trans_lt (WithTop.coe_lt_top _)).ne
  let θ := fun ω => (σ ω).untop (hfin ω)
  have hθ (ω : Ω) : (θ ω : WithTop ℝ≥0) = σ ω := WithTop.coe_untop _ _
  have hs : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)) := by
    simp_rw [hθ]
    exact shapeStop_time S.paths ha _ n T t
  have hle (ω : Ω) : (θ ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (ι.val*γ)) n ω := by
    rw [hθ]
    exact (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ι.property.1)).le.trans S.admissible.1
  obtain ⟨_,I,hI,he⟩ := S.equation f hf
  have hc := hI.compensated (g := fun z => markField γ u f z.1 z.2)
    (markField_predictable S.paths.predictable γ hf.1.continuous.measurable) (S.localCost hf)
  obtain ⟨hi,hz⟩ := stopped_compensated_mean hc θ hs
    (mark_clock ι S.paths.predictable hγ hf hle) t
  have hx : stoppedProcess (residual μ X f) σ t =ᵐ[P] (fun ω => I (min (θ ω) t) ω) := by
    filter_upwards [he] with ω hw
    have hθt : θ ω ≤ t := WithTop.coe_le_coe.mp ((hθ ω).trans_le (ht ω))
    rw [min_eq_left hθt, stoppedProcess_eq_of_ge (ht ω)]
    have hθ' : (σ ω).untopA = θ ω := by rw [← hθ]; rfl
    rw [hθ',residual,(hw _).2.2.2]
    ring
  exact ⟨hi.congr hx.symm,(integral_congr_ae hx).trans hz⟩

end Unified.Theory09
