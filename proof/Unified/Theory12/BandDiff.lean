import Unified.Theory12.WindowDiff

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {H K B : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {a b : ℝ≥0} {X Y Z : ℝ≥0 → Ω → ℝ}

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Locality on sample intervals. The deterministic endpoints need not be
stopping times selected by the path. We apply this on a countable grid. -/
theorem band_agree (rule : GridStopRule W) (p : PredictableField F H)
    (q : PredictableField F K) (r : PredictableField F B)
    (hf : LocallySquareIntegrable P H) (kf : LocallySquareIntegrable P K)
    (bf : MemLp (zeroExtendField B) 2 (planeNoise P))
    (hx : IsLocalIntegral W p X) (hy : IsLocalIntegral W q Y)
    (hz : ∀ t, Z t =ᵐ[P] integralUpTo W r bf t)
    (hc : ∀ ω, Continuous (fun t => Z t ω))
    {D : ℝ≥0 → Ω → ℝ} (hd : Adapted F D) (hdc : ∀ ω, Continuous (fun t => D t ω))
    (hab : a ≤ b) (δ c : ℝ)
    (he : ∀ t ∈ Ioc a b, ∀ ω, D t ω ∈ Icc 0 δ → ∀ y,
      B t ω y = c * (H t ω y - K t ω y)) :
    ∀ᵐ ω ∂P, (∀ t ∈ Ioc a b, D t ω ∈ Icc 0 δ) →
      Z b ω - Z a ω = c * ((X b ω - X a ω) - (Y b ω - Y a ω)) := by
  let σ (k : ℕ) (ω : Ω) :=
    min (bandStop D a δ ω) (min (energyStop H k ω) (energyStop K k ω))
  have hs (k) : IsStoppingTime F (σ k) := (band_stop hd a δ).min
    ((p.isStoppingTime_energyStop k).min (q.isStoppingTime_energyStop k))
  have hp (k) := early_mem (P := P) (k := k) p (hs k)
    (fun _ => (min_le_right ..).trans (min_le_left ..))
  have hq (k) := early_mem (P := P) (k := k) q (hs k)
    (fun _ => (min_le_right ..).trans (min_le_right ..))
  have hB (k) (t : ℝ≥0) (ht : t ∈ Ioc a b) (ω : Ω) (y : ℝ) :
      stopField (σ k) B t ω y = c * (stopField (σ k) H t ω y - stopField (σ k) K t ω y) := by
    unfold stopField
    split
    · rename_i hh
      exact he t ht ω (band_stop_inside hdc ht.1 (hh.2.trans (min_le_left ..))) y
    · simp
  have hk (k) : ∀ᵐ ω ∂P, (b : WithTop ℝ≥0) ≤ σ k ω →
      Z b ω - Z a ω = c * ((X b ω - X a ω) - (Y b ω - Y a ω)) := by
    filter_upwards [agrees_early rule p hf hx (hs k) (hp k) a,
      agrees_early rule p hf hx (hs k) (hp k) b,
      agrees_early rule q kf hy (hs k) (hq k) a,
      agrees_early rule q kf hy (hs k) (hq k) b,
      integralUpTo_stopped_ae W r bf (hs k) hz hc a,
      integralUpTo_stopped_ae W r bf (hs k) hz hc b,
      read_inc_diff W _ _ _ (hp k) (hq k) (stopField_memLp (hs k) bf) hab c (hB k)]
      with ω xa xb ya yb za zb hw
    intro hb
    have ha := (WithTop.coe_le_coe.mpr hab).trans hb
    rw [za,zb,stoppedProcess_eq_of_le ha,stoppedProcess_eq_of_le hb] at hw
    rw [xa ha,xb hb,ya ha,yb hb]
    exact hw
  filter_upwards [ae_all_iff.mpr hk,(hf.isLocalizingSequence p).tendsto_top,
    (kf.isLocalizingSequence q).tendsto_top] with ω hw h1 h2
  intro h
  have hr := lt_mem_nhds (WithTop.coe_lt_top b)
  obtain ⟨k,hk₁,hk₂⟩ := ((h1.eventually hr).and (h2.eventually hr)).exists
  exact hw k (le_min (band_stop_late h) (le_min hk₁.le hk₂.le))

end Unified.Theory12
