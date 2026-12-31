import Unified.Local16.CenterThin

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem JumpTilt.noise_center (j : JumpTilt c D μ X u l I Z Q)
    (sol : LocalSolution D c.γ μ X u)
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2))
    (hn : ∀ ω s x, 0 ≤ H ω s x) (hw : Measurable (W T))
    (hc : Vector.Converges (Q T) T (c.primitives D l u (marked H)) W)
    (hi : (∫⁻ ω, noiseClock a H T ω ^ (1/a.val) ∂Q T) < ∞) :
    Integrable (W T) (Q T) ∧ (∫ ω, W T ω ∂Q T) = 0 := by
  have : IsProbabilityMeasure (Q T) := j.probability T
  obtain ⟨hp,hg⟩ := marked_pred h
  have he : amplitudeClock a (sizeField H) 0 T = noiseClock a H T := by
    funext ω
    simp only [amplitudeClock,noiseClock,sizeField,eNorm_norm]
  have hm := clock_meas a hg T
  rw [he] at hm
  have h₀ (z) : 0 ≤ marked H z := mul_nonneg (le_max_right ..) (hn _ _ _)
  have hh (n) := j.thin_center sol hp h₀ T n
  refine center_limit hm hi (fun n => (hh n).1) hw hc ?_ (fun n => (hh n).2.1)
    (fun n => (hh n).2.2)
  intro n r hr
  have hs := c.vector_scale D j.cutoff sol.paths.predictable (fun p => (j.small p).1) hp T hr n
  rw [← (j.canonical sol).2] at hs
  refine hs.trans ?_
  unfold layerBound maximalConstant
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  apply mul_le_mul' (by norm_num : (15:ℝ≥0∞) ≤ 25)
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min ((min_le_left ..).trans (le_max_left ..)) ?_
  refine (min_le_right ..).trans (le_trans ?_ (mul_le_mul_left (le_max_right ..) _))
  rw [← he,← scaled_driver a hg T ω hr,← marked_norm]

end Unified.Local16.Control
