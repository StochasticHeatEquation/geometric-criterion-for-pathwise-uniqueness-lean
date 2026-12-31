import Unified.Theory12.Compensated
import Unified.Theory12.Diagonal

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {ι : Type*} [Countable ι]
    {f : ι → ℝ≥0 → Ω → ℝ → ℝ} {u : ι → ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℕ → Ω → ι → FiniteMeasure ℝ} {N : Ω → ι → FiniteMeasure ℝ}

set_option maxHeartbeats 700000 in
theorem gaussian_joint (W : WhiteNoise P F)
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {v : ℝ} (hv : 0 < v)
    (h : ∀ i, PredictableField F (f i)) (hi : ∀ i, MemLp (zeroExtendField (f i)) 2 (volume.prod (P.prod volume)))
    (hu : ∀ i n, PredictableField F (u i n))
    (hiu : ∀ i n, MemLp (zeroExtendField (u i n)) 2 (volume.prod (P.prod volume)))
    (hl : ∀ i, Tendsto (fun n => ∫ z, (zeroExtendField (u i n) z - zeroExtendField (f i) z)^2
      ∂(volume.prod (P.prod volume))) atTop (𝓝 0))
    (ha : ∀ i n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, observe g (M n ω i) = factor (n+1) v (μ i) g +
      whiteTestIntegral W (grid_meas n v g) (grid_bound n v g) (hu i n) (hiu i n) ω)
    (hb : ∀ i (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, observe g (N ω i) =
      (∫ y, ∫ x, heatKernel v (x-y) * g x ∂volume ∂μ i) +
      whiteTestIntegral W (line_meas v g) (line_bound v g) (h i) (hi i) ω) :
    (∀ i g, TendstoInMeasure P (fun n ω => observe g (M n ω i)) atTop
      (fun ω => observe g (N ω i))) ∧
    (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => M (s (r n)) ω) atTop (𝓝 (N ω))) := by
  have hp (i : ι) (g : ℝ →ᵇ ℝ) : TendstoInMeasure P (fun n ω => observe g (M n ω i)) atTop
      (fun ω => observe g (N ω i)) :=
    observation (M := fun n ω => M n ω i) (N := fun ω => N ω i) (μ i) hv g
      (white_terminal W v g (h i) (hi i) (hu i) (hiu i) (hl i))
      (fun n => ha i n g) (hb i g)
  exact ⟨hp, joint_weak_subseq (M := M) (N := N) (fun i j => hp i (probe j))⟩

set_option maxHeartbeats 700000 in
theorem truncated_joint (D : Stable.MarkedPRM a P F) {K : ℝ} (hK : 0 < K)
    {ν : Measure (ℝ≥0 × ℝ)} [IsFiniteMeasure ν] (hν : ν ≤ clockMeasure.prod volume)
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {v : ℝ} (hv : 0 < v)
    (h : ∀ i, PredictableField F (f i)) (hi : ∀ i, MemLp (plain (f i)) 2 (baseMeasure P))
    (hu : ∀ i n, PredictableField F (u i n))
    (hiu : ∀ i n, MemLp (plain (u i n)) 2 (baseMeasure P))
    (hl : ∀ i, Tendsto (fun n => ∫ z, (plain (u i n) z - plain (f i) z)^2
      ∂(baseMeasure P)) atTop (𝓝 0))
    (ha : ∀ i n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, observe g (M n ω i) = factor (n+1) v (μ i) g +
      compensated D hK hν (grid_meas n v g) (grid_bound n v g) (hu i n) (hiu i n) ω)
    (hb : ∀ i (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, observe g (N ω i) =
      (∫ y, ∫ x, heatKernel v (x-y) * g x ∂volume ∂μ i) +
      compensated D hK hν (line_meas v g) (line_bound v g) (h i) (hi i) ω) :
    (∀ i g, TendstoInMeasure P (fun n ω => observe g (M n ω i)) atTop
      (fun ω => observe g (N ω i))) ∧
    (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => M (s (r n)) ω) atTop (𝓝 (N ω))) := by
  have hp (i : ι) (g : ℝ →ᵇ ℝ) : TendstoInMeasure P (fun n ω => observe g (M n ω i)) atTop
      (fun ω => observe g (N ω i)) :=
    observation (M := fun n ω => M n ω i) (N := fun ω => N ω i) (μ i) hv g
      (compensated_limit D hK hν v g (h i) (hi i) (hu i) (hiu i) (hl i))
      (fun n => ha i n g) (hb i g)
  exact ⟨hp, joint_weak_subseq (M := M) (N := N) (fun i j => hp i (probe j))⟩

end Unified.Theory12
