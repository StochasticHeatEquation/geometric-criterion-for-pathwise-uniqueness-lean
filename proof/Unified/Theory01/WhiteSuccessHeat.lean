import Unified.Theory01.WhiteSuccessBound

open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Gaussian
open Unified.Local16.Control Theory05.Walsh
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.WhiteSuccess

variable {D γ K C M q η δ N : ℝ} {n : ℕ} {S : Set ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

/-- Identify the continuous heat action pointwise by testing the semigroup
against a Dirac mass. -/
theorem read_heat (f : ℝ →ᵇ ℝ) (hδ : 0 < δ) (x : ℝ) :
    Mild.heat f δ x = ∫ y, heatKernel δ (x-y) * f y := by
  let ν : FiniteMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩
  have h := (Mild.pair_heat ν f hδ).symm
  have e (y : ℝ) : HeatStart.evolve ν δ y = heatKernel δ (x-y) := by
    change (∫ z, heatKernel δ (y-z) ∂Measure.dirac x) = _
    rw [integral_dirac, ← neg_sub x y, heatKernel_neg]
  simp_rw [e] at h
  change (∫ z, Mild.heat f δ z ∂Measure.dirac x) = _ at h
  rwa [integral_dirac] at h

theorem half_pair (hd : 16 ≤ D) (ht : 0 < (T:ℝ)) (hu : (T:ℝ) < 1)
    (hm : pair μ (heatKernel D) ≤ M)
    (hi : Integrable (Theory05.Walsh.Shift.Borel.convolve (heatKernel (D/2)) T) μ.toMeasure) :
    pair μ (Theory05.Walsh.Shift.Borel.convolve (heatKernel (D/2)) T) ≤ 2*M := by
  have hp : 0 < D/2 := by linarith
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (heatKernel (D/2)) (continuous_heatKernel hp)
    (heatKernel (D/2) 0) (fun x => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hp x)
  have h (x : ℝ) : Theory05.Walsh.Shift.Borel.convolve (heatKernel (D/2)) T x ≤ 2 * heatKernel D x := by
    change Theory05.Walsh.Shift.Borel.convolve f T x ≤ _
    rw [Theory05.Walsh.Shift.Borel.on_continuous, read_heat f ht]
    exact half_convolution hd ht hu x
  have i : Integrable (heatKernel D) μ.toMeasure := by
    simpa only [zero_sub, heatKernel_neg] using HeatStart.slice_integrable μ (show 0 < D by linarith) 0
  refine (integral_mono hi (i.const_mul 2) h).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F}

/-- The likelihood and its terminal law are definitionally the ones in
short_weak, with the original process and filtration. -/
def tilted (W : WhiteNoise P F) (sol : Gaussian.Solution W γ μ X u)
    (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A) (N : ℝ) (T : ℝ≥0) :=
  law P (likelihood W (kernel_pred A.continuous.measurable sol.paths.predictable γ N T)
    (kernel_local P A.continuous hs u sol.admissible.2.le N T) T)

theorem half_mean (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A)
    (N : ℝ) (hd : 16 ≤ D) (ht : 0 < (T:ℝ)) (hu : (T:ℝ) < 1)
    (hm : pair μ (heatKernel D) ≤ M) :
    let Q := tilted W sol A hs N T
    let Y := fun ω => pair (X T ω) (heatKernel (D/2))
    IsProbabilityMeasure Q ∧ Integrable Y Q ∧
      (∫ ω, Y ω ∂Q) ≤ Real.exp (supA A) * (2*M) := by
  have hh : T ∈ Ioc (0:ℝ≥0) 1 := ⟨ht,hu.le⟩
  obtain ⟨hq,_,_,e⟩ := Theory05.Walsh.Shift.white_tilted_borel_mean W sc reg sol A hs N hh
  have hp : 0 < D/2 := by linarith
  have hbd : BddAbove (range (heatKernel (D/2))) :=
    ⟨heatKernel (D/2) 0,by rintro _ ⟨x,rfl⟩; exact heatKernel_le_at_zero hp x⟩
  obtain ⟨_,hi,_,hc,h⟩ := (e T le_rfl).2 (heatKernel (D/2))
    (continuous_heatKernel hp).measurable (heatKernel_nonneg _) hbd
  rw [norm_sup A] at h
  exact ⟨hq,hi,h.trans (mul_le_mul_of_nonneg_left (half_pair hd ht hu hm hc)
    (Real.exp_pos _).le)⟩

end Unified.Theory01.WhiteSuccess
