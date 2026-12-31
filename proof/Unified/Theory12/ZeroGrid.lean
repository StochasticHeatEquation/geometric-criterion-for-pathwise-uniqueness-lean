import Unified.Theory12.ShiftedPair

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  {S : Finset ℤ} {l : ℝ} {T : ℝ≥0} {A : S → Set ℝ} {e : S → ℝ}
  {b : ℝ → ℝ} {h : S → ℝ≥0 → ℝ} {L : ℝ≥0}
  {U V M N : ℝ≥0 → Ω → S → ℝ}

omit [F.IsComplete P] in
theorem zero_site (W : WhiteNoise P F) (A : Set ℝ) (l e : ℝ) (hb : b 0 = 0) :
    SiteNoise W A l e b 0 0 := by
  have hz : signal A l e b (0 : ℝ≥0 → Ω → ℝ) = 0 := by
    ext t ω y
    simp [signal,hb]
  unfold SiteNoise
  rw [hz]
  have hp : PredictableField F (0 : ℝ≥0 → Ω → ℝ → ℝ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  refine ⟨hp,fun _ => continuous_const,?_⟩
  intro n t
  have ht := hp.isStoppingTime_energyStop n
  have hi := hp.memLp_energyStop (P := P) n
  have hr := reads_predictable (W := W) ((hp.stopField ht).timeWindow 0 t)
    (timeWindow_memLp hi 0 t)
  exact reads_unique (reads_zero W) (reads_congr hr EventuallyEq.rfl
    (ae_of_all _ fun z => by
      simp only [zeroExtendField,timeWindow,stopField,Pi.zero_apply]
      split_ifs <;> rfl))

omit [F.IsComplete P] in
theorem zero_grid (W : WhiteNoise P F) (A : S → Set ℝ) (e : S → ℝ) (l : ℝ)
    (T : ℝ≥0) (hb : b 0 = 0) :
    ShiftedGrid W l T A e b 0 0 0 where
  adapted := fun _ _ => measurable_const
  cont := fun _ _ => continuous_const
  localNoise := fun i => zero_site W (A i) l (e i) hb
  integral := ae_of_all _ fun ω => by
    intro t _ i
    have hz (k : ℤ) : zeroOutside S 0 k = 0 := by
      unfold zeroOutside
      split <;> rfl
    simp [heatDrift,hz,pushPath,pushTerm]

theorem shifted_nonneg (hl : 0 < l) (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) (he : ∀ i, 0 ≤ e i)
    (hb : ∀ r, 0 ≤ b r) (hzero : b 0 = 0) (hL : LipschitzWith L b)
    (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hv : ShiftedGrid W l T A e b h V N) (hz : ∀ᵐ ω ∂P, ∀ i, 0 ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 ≤ V t ω i :=
  shift_order hl hA hf he hb hL hh hm hd (zero_grid W A e l T hzero) hv hz

end Unified.Theory12
