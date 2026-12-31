import Unified.Local16.Unwind
import Unified.Local16.GapLaplace

/-! The conditional exponential generator of the actual ordered mass gap.
The source integral is nonnegative and finite as a consequence of the
identity, without any expected absolute-clock hypothesis. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ c : ℝ} {s t : ℝ≥0} {B : Set Ω}

def powerRate (a : Index) (H : Ω → ℝ≥0 → ℝ → ℝ) (p : ℝ≥0 × Ω) :=
  ∫⁻ y, ‖H p.2 p.1 y‖ₑ ^ a.val ∂volume

theorem rate_predictable (a : Index) {H : Ω → ℝ≥0 → ℝ → ℝ}
    (hh : MarkedPredictable F (driver H)) :
    Measurable[F.predictable] (powerRate a H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h₀ : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => driver H (z.1.2,z.1.1,z.2)) := hh
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => driver H (z.1.2,z.1.1,z.2,1)) :=
    h₀.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (1:ℝ)))))
  simp only [driver,max_eq_left zero_le_one,mul_one] at hm
  exact (hm.eNorm.pow_const a.val).lintegral_prod_right'

def gapTest (X Y : Paths.Process Ω) (c : ℝ) (s : ℝ≥0) (ω : Ω) :=
  ENNReal.ofReal (Real.exp (-(c * massDifference X Y ω s)))

theorem gap_generator [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) (hc : 0 ≤ c)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let U := gapTest X Y c
    (∫⁻ ω in B, U t ω ∂P) = (∫⁻ ω in B, U s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro f U
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let Z := gapTransform a H I c
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  let k := ENNReal.ofReal (Real.exp (-(c*d)))
  have hi := positive_gap_equation hA hξ hγ hg hx hy ho
  obtain ⟨hm,hn,_⟩ := gap_laplace hA hξ hγ hg hx hy ho hc
  have hz : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hx.paths.initial,hy.paths.initial] with ω h k
    simp [Z,gapTransform,I,gapNoise,massDifference,amplitudeClock,h,k]
  have hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞ := by
    filter_upwards [hi.localCost t] with ω hw
    change amplitudeClock a H 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have hf : Measurable[F.predictable] f := rate_predictable a hi.predictable
  let V := fun r ω => ENNReal.ofReal (Z r ω) * clockE f (c^a.val) (r,ω)
  have he : (∫⁻ ω in B, V t ω ∂P) = (∫⁻ ω in B, V s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure :=
    unwind hm (hn.mono fun _ h r => (h r).1.le) hz hst hB hf (Real.rpow_nonneg hc _) hfin
  have hk : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hv (r ω) : k * V r ω = U r ω := by
    change ENNReal.ofReal (Real.exp (-(c*d))) *
      (ENNReal.ofReal (Real.exp (-(c * (massDifference X Y ω r - d)) -
        c ^ a.val * (amplitudeClock a H 0 r ω).toReal)) *
       ENNReal.ofReal (Real.exp (c ^ a.val * (amplitudeClock a H 0 r ω).toReal))) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    unfold U gapTest
    congr 2
    ring
  have h := congrArg (k * ·) he
  simp only [mul_add,← lintegral_const_mul' _ _ hk,← mul_assoc,hv] at h
  exact h

end Unified.Local16
