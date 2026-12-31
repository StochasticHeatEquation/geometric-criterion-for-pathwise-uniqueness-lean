import Unified.Theory12.MaxBand

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {H K B : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {a b : ℝ≥0} {X Y Z : ℝ≥0 → Ω → ℝ}

variable {D : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ} {A : Set ℝ}

def width (k : ℕ) := 1 / ((k:ℝ)+1)

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem width_lim : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def strip (D : ℝ≥0 → Ω → ℝ) (H K : ℝ≥0 → Ω → ℝ → ℝ) (k : ℕ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if D s ω ∈ Icc 0 (width k) then (width k)⁻¹ * (H s ω y - K s ω y) else 0

theorem strip_pred (h : Adapted F D) (hc : ∀ ω, Continuous (fun s => D s ω))
    (p : PredictableField F H) (q : PredictableField F K) (k : ℕ) :
    PredictableField F (strip D H K k) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField strip
  exact Measurable.ite (((continuous_pred h hc).comp measurable_fst) measurableSet_Icc)
    (measurable_const.mul (Measurable.sub p q)) measurable_const

/-- A Lipschitz difference, supported on one tile. The constant may depend
on the coordinate and the fixed mesh. -/
structure SiteDiff (D : ℝ≥0 → Ω → ℝ) (H K : ℝ≥0 → Ω → ℝ → ℝ)
    (C : ℝ) (A : Set ℝ) : Prop where
  nonneg : 0 ≤ C
  meas : MeasurableSet A
  finite : volume A ≠ ⊤
  lip : ∀ s ω y, |H s ω y - K s ω y| ≤ C * |D s ω|
  vanish : ∀ s ω y, y ∉ A → H s ω y = K s ω y

omit m in
theorem strip_bound (h : SiteDiff D H K C A) (s : ℝ≥0) (ω : Ω) (y : ℝ) (k : ℕ) :
    |strip D H K k s ω y| ≤ C := by
  unfold strip
  split
  · rename_i hs
    rw [abs_mul,abs_of_pos (inv_pos.mpr (width_pos k)),inv_mul_le_iff₀ (width_pos k),mul_comm]
    exact (h.lip s ω y).trans (mul_le_mul_of_nonneg_left
      ((abs_of_nonneg hs.1).le.trans hs.2) h.nonneg)
  · simpa using h.nonneg

omit m in
theorem strip_zero (h : SiteDiff D H K C A) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ∀ᶠ k in atTop, strip D H K k s ω y = 0 := by
  rcases le_or_gt (D s ω) 0 with h0|h0
  · rcases h0.eq_or_lt with hz|hz
    · have he := h.lip s ω y
      rw [hz,abs_zero,mul_zero,abs_nonpos_iff] at he
      exact Eventually.of_forall fun k => by simp [strip,he]
    exact Eventually.of_forall fun k => by simp [strip,hz.not_ge]
  filter_upwards [width_lim.eventually (gt_mem_nhds h0)] with k hk
  simp [strip,hk.not_ge]

def tube (T : ℝ≥0) (A : Set ℝ) (Ω : Type*) :=
  Icc (0:ℝ) (T:ℝ) ×ˢ ((univ : Set Ω) ×ˢ A)

theorem tube_mem (P : Measure Ω) [IsProbabilityMeasure P] (hA : MeasurableSet A)
    (hf : volume A ≠ ⊤) (T : ℝ≥0) (C : ℝ) :
    MemLp ((tube T A Ω).indicator (fun _ => C)) 2 (planeNoise P) := by
  have hm : MeasurableSet (tube T A Ω) := measurableSet_Icc.prod (MeasurableSet.univ.prod hA)
  refine memLp_indicator_const 2 hm.nullMeasurableSet C (.inr ?_)
  rw [planeNoise,tube,Measure.prod_prod,Measure.prod_prod,measure_univ,Real.volume_Icc]
  finiteness

omit m in
theorem tube_bound (h : SiteDiff D H K C A) (T : ℝ≥0) (z : ℝ × Ω × ℝ) (k : ℕ) :
    |zeroExtendField (timeWindow 0 T (strip D H K k)) z| ≤
      |(tube T A Ω).indicator (fun _ => C) z| := by
  simp only [zeroExtendField,timeWindow]
  split_ifs with h0 hs
  · by_cases ha : z.2.2 ∈ A
    · have hz : z ∈ tube T A Ω := ⟨⟨h0,Real.toNNReal_le_iff_le_coe.mp hs.2⟩,mem_univ _,ha⟩
      rw [indicator_of_mem hz, abs_of_nonneg h.nonneg]
      exact strip_bound h _ _ _ _
    · simp [strip,h.vanish _ _ _ ha]
  all_goals simp

end Unified.Theory12
