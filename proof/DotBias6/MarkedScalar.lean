import DotBias6.MarkedTail
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F}

variable {X Y : Paths.Process Ω} {Z L K : ℝ≥0 → Ω → ℝ}


theorem original_marked_scalar
    (mc : StableMassChange D X Y T Z (Bias.law P Z T) R L K)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {σ : Ω → ℝ≥0}
    (hr : r ≤ v) (hv : v ≤ T) (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H)
    (hz : ∀ ω t y, t ∉ Ioc r (σ ω) → H t ω y = 0)
    (hu : ∀ z, |g z| ≤ ‖H z.2.1 z.1 z.2.2.1‖ * max z.2.2.2 0)
    (hi : Compensated D g I)
    (hB : ∀ᵐ ω ∂Bias.law P Z T, Tail.clock a.val r v H ω ≤ B)
    (hA : ∀ᵐ ω ∂Bias.law P Z T, Tail.clock a.val r (σ ω) (fun t ω y => R ω t y) ω ≤ A) :
    CompensatedTail (Bias.law P Z T) F a.val (biasTailConstant a) B A r v I := by
  intro l hl G hG
  have hc := qcamp_mass mc (withDensity_absolutelyContinuous _ _)
  have h0 (z : Ω × Point) (ht : z.2.1 ∉ Ioc r (σ z.1)) : g z = 0 := by
    simpa [hz _ _ _ ht] using hu z
  have hh := scalar_Q_tail hc hi hr hv (fun z ht => h0 z fun hp => ht.not_gt hp.1) hl hG
  refine (measure_mono ?_).trans (hh.trans ?_)
  · rintro ω ⟨hw,t,ht,h'⟩
    exact ⟨hw,t,ht.2,h'⟩
  rw [← tail_scaling a.property.1,biasTailConstant,mul_assoc,mul_assoc]
  refine mul_le_mul' (by norm_num : (400:ℝ≥0∞) ≤ 25600) ?_
  rw [← mul_assoc,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hB,ae_restrict_of_ae hA] with ω hw ha
  have he := (amplitudeClock_eq a (fun t ω y => R ω t y) r (σ ω) ω).le.trans ha
  exact (fee_clock h mc.predictable mc.nonneg ω ((clock_slice a ω _ (hs ω)).trans hw)
    he (fun p => h0 (ω,p)) (fun p => hu (ω,p)) hl).trans (mul_le_mul_left (le_max_right ..) _)

def budget (α l B A : ℝ) :=
  l ^ (-α) * B + l ^ (-(α-1)) * B ^ ((α-1)/α) * A ^ (1/α)

theorem budget_eq {α l B A C : ℝ} (ha : 1 < α) (hl : 0 < l)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ A) :
    ENNReal.ofReal (C * budget α l B A) = ENNReal.ofReal C *
      (ENNReal.ofReal l ^ (-α) * ENNReal.ofReal B +
        ENNReal.ofReal l ^ (-(α-1)) * ENNReal.ofReal B ^ ((α-1)/α) *
        ENNReal.ofReal A ^ (1/α)) := by
  have hα := zero_lt_one.trans ha
  have hp := sub_pos.mpr ha
  rw [budget,ENNReal.ofReal_mul hc,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_rpow_of_pos hl,
    ENNReal.ofReal_rpow_of_pos hl,ENNReal.ofReal_rpow_of_nonneg hb (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hd (by positivity)]

theorem CompensatedTail.real {E : Type*} [NormedAddCommGroup E] {N : ℝ≥0 → Ω → E}
    {α l B A : ℝ} {C : ℝ≥0∞} (h : CompensatedTail Q F α C (ENNReal.ofReal B)
      (ENNReal.ofReal A) r v N) (hC : C ≠ ∞) (ha : 1 < α) (hb : 0 ≤ B) (hd : 0 ≤ A)
    (hl : 0 < l) (G : Set Ω) (hG : MeasurableSet[F r] G) :
    Q (G ∩ {ω | ∃ t ∈ Icc r v, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (C.toReal * budget α l B A) * Q G := by
  rw [budget_eq ha hl hb ENNReal.toReal_nonneg hd, ENNReal.ofReal_toReal hC]
  exact h l hl G hG

#print axioms original_marked_scalar
#print axioms CompensatedTail.real
end DotBias6
