import Unified.Theory12.StepKernel
import Unified.Theory12.Response

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open scoped Matrix

variable {n : ℕ} {T ξ γ : ℝ}

def sigma0 (ξ γ r : ℝ) := (max 0 r + ξ) ^ γ - ξ ^ γ

theorem sigma0_zero (ξ γ : ℝ) : sigma0 ξ γ 0 = 0 := by simp [sigma0]

theorem sigma0_lip (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (r s : ℝ) :
    |sigma0 ξ γ r - sigma0 ξ γ s| ≤ γ * ξ ^ (γ-1) * |r-s| := by
  simpa only [sigma0,Couple.shifted,Set.indicator_univ] using
    Couple.shifted_lipschitz Set.univ 0 hξ hg hg' s r

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

def blockNoise (T ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (j : sites n)
    (z : ℝ × Ω × ℝ) :=
  before T z.1 ((tile n j.val).indicator (fun _ =>
    Real.sqrt 2 * sigma0 ξ γ (X z.1.toNNReal z.2.1 j) / (1/n)) z.2.2)

def cellField (X : ℝ≥0 → Ω → sites n → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) := stair (X s ω) y

/-- The given finite integral equation. M is the site noise integral held
constant after T. The same W is used for every coordinate. -/
structure CellLaw (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (X : ℝ≥0 → Ω → sites n → ℝ) (M : ℝ → Ω → sites n → ℝ) : Prop where
  pred : ∀ i : sites n, Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.1 p.2 i)
  path : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X t ω i)
  measurable : ∀ i, Measurable (fun p : ℝ × Ω => M p.1 p.2 i)
  equation : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ i,
    X t.toNNReal ω i = seed n μ i +
      (∫ s in (0:ℝ)..t,
        (zeroOutside (sites n) (X s.toNNReal ω) (i.val+1) +
         zeroOutside (sites n) (X s.toNNReal ω) (i.val-1) - 2 * X s.toNNReal ω i) /
          (2*(1/(n:ℝ))^2)) + M t ω i
  noise : ∀ j s, Reads W (fun ω => M s ω j)
    (fun z => before s z.1 (blockNoise T ξ γ X j z))

variable {W : WhiteNoise P F} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
  {M : ℝ → Ω → sites n → ℝ}

theorem cell_pred (h : CellLaw W μ T ξ γ X M) (hn : 0 < n) :
    PredictableField F (cellField X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField
  simp only [cellField, ← step_single hn]
  exact Finset.measurable_fun_sum _ fun j _ => by
    unfold Set.indicator
    exact Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from
      measurableSet_Ico)) ((h.pred j).comp measurable_fst) measurable_const

theorem block_meas (h : CellLaw W μ T ξ γ X M) (j : sites n) :
    Measurable (blockNoise T ξ γ X j) := by
  have hp := (h.pred j).mono (predictable_le_ambient F) le_rfl
  have hm : Measurable (fun z : ℝ × Ω × ℝ => X z.1.toNNReal z.2.1 j) :=
    hp.comp ((measurable_fst.real_toNNReal).prodMk measurable_snd.fst)
  unfold blockNoise before Set.indicator sigma0
  apply Measurable.ite (measurable_fst measurableSet_Ico) _ measurable_const
  apply Measurable.ite (measurable_snd.snd (show MeasurableSet (tile n j.val) from
    measurableSet_Ico)) _ measurable_const
  fun_prop

theorem cell_variation (h : CellLaw W μ T ξ γ X M) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (i : sites n) :
    Reads W (fun ω => X t.toNNReal ω i - (semigroup n t *ᵥ seed n μ) i)
      (fun z => ∑ j, semigroup n (t-z.1) i j * before t z.1 (blockNoise T ξ γ X j z)) := by
  apply grid_variation (seed n μ) ht.1 (X := fun r => X r.toNNReal) _ _
    h.measurable (block_meas h) h.noise i
  · exact h.path.mono fun _ hw j => (hw j).comp continuous_real_toNNReal
  · filter_upwards [h.equation] with ω hw
    intro r hr j
    simp only [driftPath,gen_test]
    exact hw r ⟨hr.1, hr.2.trans ht.2⟩ j

def startValue (n : ℕ) (μ : Measure ℝ) (t x : ℝ) := ∫ y, density (box n) n t x y ∂μ

def forcing (ξ γ : ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  Real.sqrt 2 * sigma0 ξ γ (f z.1.toNNReal z.2.1 z.2.2)

theorem grid_mild [IsFiniteMeasure μ] (h : CellLaw W μ T ξ γ X M) (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    Reads W (fun ω => cellField X t.toNNReal ω x - startValue n μ t x)
      (fun z => density (box n) n (t-z.1) x z.2.2 *
        before t z.1 (forcing ξ γ (cellField X) z)) := by
  unfold cellField startValue
  rw [← seed_integral hn μ t x]
  by_cases hx : cell n x ∈ sites n
  · let i : sites n := ⟨cell n x,hx⟩
    have hi : cell n x = i.val := rfl
    refine reads_congr (cell_variation h ht i) (ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun z => ?_)
    · simp only [stair_inside hi]
    · by_cases hz : z.1 ∈ Set.Ico 0 t
      · have hz' : z.1 ∈ Set.Ico 0 T := ⟨hz.1,hz.2.trans_le ht.2⟩
        simp only [before,hz,hz',ite_true,blockNoise,forcing]
        exact (step_row hn i hi (t-z.1) z.2.2 (X z.1.toNNReal z.2.1)
          (fun r => Real.sqrt 2 * sigma0 ξ γ r)).symm
      · simp [before,hz]
  · refine reads_congr (reads_zero W) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
    · simp [stair_outside hx]
    · simp [kernel_out _ (.inr hx)]

end Unified.Theory12
