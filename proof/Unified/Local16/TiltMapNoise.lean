import Unified.Local16.TiltLinear
import Unified.TailJump

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E} {L : ℝ≥0 → Ω → E}

variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E} {J M : ℝ≥0 → Ω → E}
  {U V : ℝ≥0 → Ω → ℝ → E}

omit m in
theorem map_clock_aux {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y W : ℝ≥0 → Ω → ℝ → G}
    (a : Index) (R : G →L[ℝ] G) (hv : ∀ s ω y, W s ω y = R (Y s ω y))
    (T : ℝ≥0) (ω : Ω) (h : Tail.clock a.val 0 T Y ω ≠ ∞) :
    Tail.clock a.val 0 T W ω ≠ ∞ := by
  have ha := (zero_lt_one.trans a.property.1).le
  have hf := ENNReal.rpow_ne_top_of_nonneg (x := ‖R‖ₑ) ha eNorm_ne_top
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf h)
  rw [Tail.clock,Tail.clock,← lintegral_const_mul' _ _ hf]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hf]
  apply lintegral_mono
  intro y
  dsimp only
  rw [hv,← ENNReal.mul_rpow_of_nonneg _ _ ha]
  apply ENNReal.rpow_le_rpow _ ha
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (R.le_opNorm _)

theorem JumpTilt.map_noise [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (b : HilbertBasis ι ℝ E) (h : Tail.Pred F U)
    (R : E →L[ℝ] E) (hv : ∀ s ω y, V s ω y = R (U s ω y))
    (hi : ∀ᵐ ω ∂P, Tail.clock a.val 0 T U ω ≠ ∞)
    (hc : ∀ ω, IntegrableOn (fun p => c.field l u (ω,p) •
      marked (fun w s => U s w) (ω,p)) (before T) (intensity a))
    (hL : Vector.Converges (Q T) T
      (c.primitives D l u (marked (fun w s => U s w))) L) :
    ∃ M : ℝ≥0 → Ω → E, Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked (fun w s => V s w))) M ∧
      ∀ᵐ ω ∂Q T, ∀ t ≤ T, M t ω = R (L t ω) := by
  have hV : Tail.Pred F V := by
    rw [show V = fun s ω y => R (U s ω y) from funext fun s => funext fun ω => funext (hv s ω)]
    exact h.comp R.continuous.measurable
  have hf := hi.mono (fun ω => map_clock_aux a R hv T ω)
  obtain ⟨J,hJ⟩ := Tail.jump_exists b D hV MeasurableSet.univ hf
  have hW : ∀ᵐ ω ∂P, noiseClock a (fun ω s => V s ω) T ω < ∞ := by
    filter_upwards [hf] with ω hw
    rw [noiseClock_eq]
    exact lt_top_iff_ne_top.mpr hw
  obtain ⟨M,hA,hC,ht,_⟩ := j.noise hs (H := fun ω s => V s ω) hV T hW
  have hM : Vector.Converges (Q T) T (c.primitives D l u (marked (fun ω s => V s ω))) M :=
    fun _ hr => (ht _ hr).1
  exact ⟨M,hA,hC,hM,j.commute hs h R hv hV hJ hc hL hM⟩

end Unified.Local16.Control
