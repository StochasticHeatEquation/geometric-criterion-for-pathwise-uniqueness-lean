import Unified.Local16.TiltWeightedStop

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

open Unified.BridgeScale Unified.Tail
variable {d : ℝ}

theorem strip_le {r : ℝ≥0} (hr : r ≤ T) :
    Weighted.strip 0 r ≤ Clock.spaceTime T := by
  rw [Weighted.strip,Clock.spaceTime]
  have h : Ioo (0:ℝ) r ⊆ Ioc (0:ℝ) T :=
    fun _ hx => ⟨hx.1,hx.2.le.trans (NNReal.coe_le_coe.mpr hr)⟩
  exact Measure.prod_mono (Measure.restrict_mono h le_rfl) le_rfl

theorem strip_volume (r : ℝ≥0) : Weighted.strip 0 r ≤ (volume : Measure Plane) := by
  apply (strip_le (T := r) le_rfl).trans
  rw [spaceTime_eq]
  exact Measure.restrict_le_self

theorem strip_points (r : ℝ≥0) :
    ∀ᵐ p ∂Weighted.strip 0 r, 0 < p.1 ∧ p.1 < (r:ℝ) := by
  rw [Weighted.strip,Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1

omit m in
theorem Damped.strip_le_flow {hT : (T:ℝ) < 1} {ω : Ω} {M N : Space} {r : ℝ≥0}
    (h : c.Damped hT.le μ u ω M) (hd : 4 ≤ d) (hr : r ≤ T)
    (he : through r (Weighted.weight hd hT M) = through r N) :
    ∀ᵐ p ∂Weighted.strip 0 r, c.weightedField d u ω p ≤ ‖Weighted.flow μ d p + N p‖ₑ := by
  obtain ⟨U,_,_,hb,hv⟩ := h
  have hw := through_ae r (Weighted.weight hd hT M)
  rw [he] at hw
  have ha := ae_mono (strip_volume r)
  filter_upwards [strip_points r,ha hb,ae_mono (strip_le hr) hv,ha hw,ha (through_ae r N),
    ha (Weighted.weight_ae hd hT M)] with p hp h₁ h₂ h₃ h₄ h₅
  have hi : p ∈ {q : Plane | q.1 ≤ (r:ℝ)} := hp.2.le
  have hs : p ∈ Weighted.window 0 T := ⟨⟨hp.1,hp.2.trans_le (NNReal.coe_le_coe.mpr hr)⟩,trivial⟩
  rw [h₄,indicator_of_mem hi,indicator_of_mem hi,h₅,indicator_of_mem hs] at h₃
  rw [weightedField,Real.eNorm_eq_ofReal_abs,Weighted.flow,h₂,h₃,← mul_add]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (add_le_of_nonpos_right h₁)
    (heatKernel_nonneg _ _)).trans (le_abs_self _))

omit m in
theorem Damped.strip_norm {hT : (T:ℝ) < 1} {ω : Ω} {M N : Space} {r : ℝ≥0} {m₀ : ℝ}
    (h : c.Damped hT.le μ u ω M) (hd : 4 ≤ d) (hr : r ≤ T)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀)
    (he : through r (Weighted.weight hd hT M) = through r N) :
    Weighted.l2 r (c.weightedField d u ω) ≤ ENNReal.ofReal (2 * Weighted.C * m₀) + ‖N‖ₑ := by
  have hq := (NNReal.coe_le_coe.mpr hr).trans_lt hT
  obtain ⟨hf,hf'⟩ := Weighted.flow_norm μ hd r.val_nonneg hq hm
  have hN : MemLp (⇑N) 2 (Weighted.strip 0 r) := (Lp.memLp N).mono_measure (strip_volume r)
  have hi := h.strip_le_flow hd hr he
  trans eLpNorm (Weighted.flow μ d + ⇑N) 2 (Weighted.strip 0 r)
  · erw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf.add hN).aestronglyMeasurable,ENNReal.toReal_ofNat,Weighted.l2]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [hi] with p hp
    exact ENNReal.rpow_le_rpow hp (by norm_num)
  · rw [Lp.eNorm_def]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add hf' (eLpNorm_mono_measure _ (strip_volume r)))

end Unified.Local16.Control
