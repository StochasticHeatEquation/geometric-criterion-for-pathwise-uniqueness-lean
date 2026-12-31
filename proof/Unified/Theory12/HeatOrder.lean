import Unified.Theory12.BandOrder

noncomputable section
open MeasureTheory Filter Topology SheTheorem Set TopologicalSpace
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12

variable {S : Finset ℤ} {T : ℝ≥0} {l : ℝ} {U V M N : ℝ≥0 → S → ℝ}

def heatDrift (l : ℝ) (U : ℝ≥0 → S → ℝ) (i : S) (s : ℝ) :=
  (zeroOutside S (U s.toNNReal) (i.val+1) + zeroOutside S (U s.toNNReal) (i.val-1) -
    2 * U s.toNNReal i) / (2*l^2)

theorem heatDrift_cont (l : ℝ) (hc : ∀ i, Continuous (fun t => U t i)) (i : S) :
    Continuous (heatDrift l U i) := by
  have hz (k : ℤ) : Continuous (fun s : ℝ => zeroOutside S (U s.toNNReal) k) := by
    by_cases h : k ∈ S
    · simpa only [zeroOutside,dite_eq_left h] using
        (show Continuous (fun s : ℝ => U s.toNNReal ⟨k,h⟩) from
          (hc _).comp continuous_real_toNNReal)
    · simp only [zeroOutside,dite_eq_right h]
      exact continuous_const
  exact (((hz _).add (hz _)).sub
    (continuous_const.mul ((hc i).comp continuous_real_toNNReal))).div_const _

theorem heatDrift_le (hl : 0 < l) {i : S} {δ s : ℝ} (hδ : 0 < δ)
    (hi : 0 ≤ U s.toNNReal i - V s.toNNReal i)
    (hd : ∀ j, U s.toNNReal j - V s.toNNReal j ≤ δ) :
    heatDrift l U i s - heatDrift l V i s ≤ δ / l^2 := by
  have hz (k : ℤ) :
      zeroOutside S (U s.toNNReal) k - zeroOutside S (V s.toNNReal) k ≤ δ := by
    by_cases h : k ∈ S
    · simpa only [zeroOutside,dite_eq_left h] using hd ⟨k,h⟩
    · simp [zeroOutside,h,hδ.le]
  unfold heatDrift
  rw [← sub_div,div_le_iff₀ (by positivity),show δ/l^2 * (2*l^2) = 2*δ by field_simp]
  linarith [hz (i.val+1),hz (i.val-1)]

theorem integrated_heat_bound (hl : 0 < l) (hc : ∀ i, Continuous (fun t => U t i))
    (hd : ∀ i, Continuous (fun t => V t i)) (i : S) {a b : ℝ≥0} (hab : a ≤ b)
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ u ∈ Icc a b, 0 ≤ U u i - V u i ∧ ∀ j, U u j - V u j ≤ δ) :
    (∫ s in (a:ℝ)..b, heatDrift l U i s) - (∫ s in (a:ℝ)..b, heatDrift l V i s)
      ≤ ((b:ℝ) - a) * (δ/l^2) := by
  have hu := (heatDrift_cont l hc i).intervalIntegrable (a:ℝ) b (μ := volume)
  have hv := (heatDrift_cont l hd i).intervalIntegrable (a:ℝ) b (μ := volume)
  rw [← intervalIntegral.integral_sub hu hv]
  have he : (∫ _s in (a:ℝ)..b, δ/l^2) = ((b:ℝ) - a) * (δ/l^2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← he]
  refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hab) (hu.sub hv)
    intervalIntegrable_const ?_
  intro s hs
  have hs' : s.toNNReal ∈ Icc a b :=
    ⟨by simpa using Real.toNNReal_mono hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  exact heatDrift_le hl hδ (hb _ hs').1 (hb _ hs').2

def HeatPath (l : ℝ) (T : ℝ≥0) (u : S → ℝ) (U M R : ℝ≥0 → S → ℝ) : Prop :=
  ∀ t ≤ T, ∀ i, U t i = u i + (∫ s in (0:ℝ)..t, heatDrift l U i s) + M t i + R t i

theorem heat_step (hl : 0 < l) (hc : ∀ i, Continuous (fun t => U t i))
    (hd : ∀ i, Continuous (fun t => V t i))
    {u v : S → ℝ} {R : ℝ≥0 → S → ℝ}
    (hu : HeatPath l T u U M 0) (hv : HeatPath l T v V N R)
    (hr : ∀ i, Monotone (fun t => R t i)) :
    StepBound l T (fun i t => U t i - V t i) (fun i t => M t i) (fun i t => N t i) := by
  intro i a b hab hbt δ hδ h
  have hh := integrated_heat_bound hl hc hd i hab hδ h
  have splitU := intervalIntegral.integral_add_adjacent_intervals
    ((heatDrift_cont l hc i).intervalIntegrable 0 (a:ℝ) (μ := volume))
    ((heatDrift_cont l hc i).intervalIntegrable (a:ℝ) b)
  have splitV := intervalIntegral.integral_add_adjacent_intervals
    ((heatDrift_cont l hd i).intervalIntegrable 0 (a:ℝ) (μ := volume))
    ((heatDrift_cont l hd i).intervalIntegrable (a:ℝ) b)
  have hu1 := hu a (hab.trans hbt) i
  have hu2 := hu b hbt i
  simp only [Pi.zero_apply,add_zero] at hu1 hu2
  linarith only [hu1,hu2,hv a (hab.trans hbt) i,hv b hbt i,hr i hab,hh,splitU,splitV]

end Unified.Theory12
