import Unified.Local16.HeatProject

/-! Causal stopping at the actual space-time heat input of a local
solution driven by the same PRM as the likelihood. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Conv Unified.BridgeScale Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {c : Control a} {l : ℝ} {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω}

def splitTime (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :=
  (min (τ ω) (T : WithTop ℝ≥0)).untop
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne

omit m in
theorem splitTime_coe (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    (splitTime τ T ω : WithTop ℝ≥0) = min (τ ω) (T : WithTop ℝ≥0) :=
  WithTop.coe_untop _ _

omit m in
theorem clock_stop_eq {E : Type*} [NormedAddCommGroup E] (τ : Ω → WithTop ℝ≥0)
    (a : Index) (H : Ω → ℝ≥0 → ℝ → E) (T : ℝ≥0) (ω : Ω) :
    noiseClock a (stoppedInput τ H) T ω = noiseClock a H (splitTime τ T ω) ω := by
  have hs : Ioc (0:ℝ≥0) (splitTime τ T ω) ⊆ Ioc 0 T := by
    apply Ioc_subset_Ioc_right
    apply WithTop.coe_le_coe.mp
    rw [splitTime_coe]
    exact min_le_right ..
  unfold noiseClock
  rw [← inter_eq_self_of_subset_left hs,← Measure.restrict_restrict measurableSet_Ioc,
    ← lintegral_indicator (show MeasurableSet (Ioc (0:ℝ≥0) (splitTime τ T ω)) from measurableSet_Ioc)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  by_cases ht : (s : WithTop ℝ≥0) ≤ τ ω
  · have hu : s ≤ splitTime τ T ω := by
      apply WithTop.coe_le_coe.mp
      rw [splitTime_coe]
      exact le_min ht (WithTop.coe_le_coe.mpr hs'.2)
    rw [indicator_of_mem (show s ∈ Ioc 0 (splitTime τ T ω) from ⟨hs'.1,hu⟩)]
    exact lintegral_congr fun y => by rw [stopped_eq y ⟨hs'.1,ht⟩]
  · have hu : s ∉ Ioc 0 (splitTime τ T ω) := by
      intro h
      have hv := WithTop.coe_le_coe.mpr h.2
      rw [splitTime_coe] at hv
      exact ht (hv.trans (min_le_left ..))
    rw [indicator_of_notMem hu]
    have he (y) := stopped_zero (H := H) (τ := τ) (ω := ω) (s := s) y (fun h => ht h.2)
    simp [he,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]

theorem JumpTilt.stopped_heat [F.IsComplete P] [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (h : LocalSolution D c.γ μ X u)
    (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    let H := heatInput T c.γ u
    let A := fun ω => noiseClock a H (splitTime τ T ω) ω
    let B := 15 * max 1 (C a)
    ∃ L M : ℝ≥0 → Ω → Space,
      Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked H)) L ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked (stoppedInput τ H))) M ∧
      (∀ᵐ ω ∂Q T, (∀ t ≤ splitTime τ T ω, L t ω = M t ω) ∧
        ∀ t ≤ T, through (splitTime τ T ω) (L t ω) = through (splitTime τ T ω) (M t ω)) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size M) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q T := by
  intro H A B
  have hp : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2) :=
    integrand_pred h.paths.predictable T c.γ
  have hi := heat_clock h T
  obtain ⟨L,ha,hc,ht,_⟩ := j.noise h hp T hi
  have hL : Vector.Converges (Q T) T (c.primitives D l u (marked H)) L := fun _ hr => (ht _ hr).1
  have hi' := (j.equivalent T _).mpr hi
  rw [(j.canonical h).2] at hi' hL ⊢
  obtain ⟨M,ha',hc',hM,he,hq⟩ := c.causal D j.cutoff h.paths.predictable (fun p => (j.small p).1)
    hτ hp T hi' hL
  refine ⟨L,M,ha,hc,ha',hc',hL,hM,?_,?_⟩
  · filter_upwards [he] with ω hw
    have hu : (splitTime τ T ω : WithTop ℝ≥0) ≤ τ ω := by rw [splitTime_coe]; exact min_le_left ..
    have hv : splitTime τ T ω ≤ T := by
      apply WithTop.coe_le_coe.mp
      rw [splitTime_coe]
      exact min_le_right ..
    exact ⟨fun t hts => hw.1 t (hts.trans hv) ((WithTop.coe_le_coe.mpr hts).trans hu),
      hw.2 _ hu (through _) (fun _ hs _ y => through_input hs.le T c.γ u ω y)⟩
  · simpa only [clock_stop_eq,A] using hq

end Unified.Local16.Control
