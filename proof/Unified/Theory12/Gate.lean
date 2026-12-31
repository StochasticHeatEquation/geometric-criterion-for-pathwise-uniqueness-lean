import Unified.Theory12.LocalCell

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

def capTime (τ : Ω → WithTop ℝ≥0) (T : ℝ) (ω : Ω) := min (τ ω) (↑T.toNNReal)

def gate (T ξ γ : ℝ) (v : ℝ≥0 → Ω → ℝ → ℝ) (j : sites n) (z : ℝ × Ω × ℝ) :=
  (tile n j.val).indicator (fun _ => burn T ξ γ v z / (1/n)) z.2.2

theorem noise_ne (P : Measure Ω) [IsProbabilityMeasure P] (s : ℝ) :
    ∀ᵐ z ∂planeNoise P, z.1 ≠ s :=
  Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ r : ℝ ∂volume, r ≠ s by simp [ae_iff])

theorem gate_meas {v : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F v)
    (j : sites n) : Measurable (gate T ξ γ v j) := by
  unfold gate Set.indicator
  exact Measurable.ite (measurable_snd.snd (show MeasurableSet (tile n j.val) from
    measurableSet_Ico)) ((burn_meas T ξ γ h).div_const _) measurable_const

omit [IsProbabilityMeasure P] in
theorem gate_L2 {v : ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (burn T ξ γ v) 2 (planeNoise P)) (j : sites n) :
    MemLp (gate T ξ γ v j) 2 (planeNoise P) := by
  have hm : MeasurableSet {z : ℝ × Ω × ℝ | z.2.2 ∈ tile n j.val} :=
    measurable_snd.snd (show MeasurableSet (tile n j.val) from measurableSet_Ico)
  refine ((hi.mul_const (1/(n:ℝ))⁻¹).indicator hm.nullMeasurableSet).ae_eq (ae_of_all _ fun z => ?_)
  simp only [gate,div_eq_mul_inv,Set.indicator,mem_ofPred_eq]

theorem gate_eq (hn : 0 < n) (hT : 0 ≤ T) (j : sites n) :
    gate T ξ γ (stopField τ (cellField X)) j =ᵐ[planeNoise P]
      zeroExtendField (stopField (capTime τ T) (siteSource ξ γ X j)) := by
  filter_upwards [noise_ne P T] with z hz
  have ht : z.1.toNNReal ≤ T.toNNReal ↔ z.1 < T := by
    rw [Real.toNNReal_le_iff_le_coe, Real.coe_toNNReal _ hT,lt_iff_le_and_ne]
    simp [hz]
  by_cases hy : z.2.2 ∈ tile n j.val
  · have hj := (tile_iff hn _ _).mp hy
    simp only [gate,Set.indicator_of_mem hy,burn,frame_value,cellField,stopField,
      zeroExtendField,capTime,siteSource,stair_inside (i := j) hj,le_min_iff,
      WithTop.coe_le_coe,ht,Real.toNNReal_pos,mem_Ioo]
    split_ifs <;> first | rfl | (simp [sigma0_zero]; done) | grind
  · simp only [gate,Set.indicator_of_notMem hy,zeroExtendField,stopField,siteSource]
    split_ifs <;> rfl

theorem window_read {H : ℝ≥0 → Ω → ℝ → ℝ} {B : ℝ × Ω × ℝ → ℝ} {Y : Ω → ℝ}
    (hp : PredictableField F H) (hi : MemLp (zeroExtendField H) 2 (planeNoise P))
    (hb : B =ᵐ[planeNoise P] zeroExtendField H) (s : ℝ)
    (he : Y =ᵐ[P] integralUpTo W hp hi s.toNNReal) :
    Reads W Y (fun z => before s z.1 (B z)) := by
  refine reads_congr (reads_predictable (hp.timeWindow 0 s.toNNReal)
    (timeWindow_memLp hi 0 s.toNNReal) (W := W)) he ?_
  filter_upwards [hb,noise_ne P s,noise_time_ne P] with z hz hzs hz0
  have ht : z.1.toNNReal ∈ Ioc 0 s.toNNReal ↔ z.1 ∈ Ico 0 s := by
    rw [mem_Ioc,mem_Ico,Real.toNNReal_pos,Real.toNNReal_le_iff_le_coe,Real.coe_toNNReal']
    grind
  simp only [before,hz,zeroExtendField,timeWindow,ht]
  split_ifs <;> rfl

end Unified.Theory12
