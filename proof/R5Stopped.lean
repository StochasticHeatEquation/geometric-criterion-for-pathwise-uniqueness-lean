import R4WhiteBox
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsRightContinuous] [F.IsComplete P]
    {H K G : ℝ≥0 → Ω → ℝ → ℝ} {A : Set Ω}

omit [F.IsComplete P] in
theorem stop_below (h : PredictableField F H)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ) {n : ℕ}
    (he : ∀ ω, τ ω ≤ energyStop H n ω) :
    MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
  have e : stopField τ H = stopField τ (stopField (energyStop H n) H) := by
    funext s ω y
    unfold stopField
    split
    · rename_i h
      rw [ite_eq_left (And.intro h.1 (h.2.trans (he ω)))]
    rfl
  rw [e]
  exact stopField_memLp ht (h.memLp_energyStop n)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem stopped_mask (h : PredictableField F H) (k : PredictableField F K)
    (g : PredictableField F G) (hA : MeasurableSet[F 0] A)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (a : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)))
    (b : MemLp (zeroExtendField (stopField τ K)) 2 (volume.prod (P.prod volume)))
    (c : MemLp (zeroExtendField (stopField τ G)) 2 (volume.prod (P.prod volume)))
    {t : ℝ≥0} (ht1 : t ≤ 1)
    (he : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ ω y,
      G s ω y = A.indicator (fun v => H s v y - K s v y) ω) :
    ∀ᵐ ω ∂P, (integralUpTo W (g.stopField ht) c t) ω =
      A.indicator (fun v => (integralUpTo W (h.stopField ht) a t) v -
        (integralUpTo W (k.stopField ht) b t) v) ω := by
  have pm : PredictableField F (H - K) := Measurable.sub h k
  have dm : MemLp (zeroExtendField (stopField τ (H-K))) 2 (volume.prod (P.prod volume)) := by
    have e : stopField τ (H-K) = stopField τ H - stopField τ K := by
      funext s ω y
      simp only [stopField,Pi.sub_apply]
      split <;> simp
    rw [e,Gaussian.TailWalsh.extend_sub]
    exact a.sub b
  have onA := integralUpTo_sub_congr_event W (g.stopField ht) c (pm.stopField ht) dm
      (show 0 ≤ t from bot_le) hA (fun ω hω q hq y => by
        simp only [stopField,Pi.sub_apply,he q ⟨hq.1,hq.2.trans ht1⟩,indicator_of_mem hω])
  have offA := integralUpTo_sub_zero_event W (g.stopField ht) c
      (show 0 ≤ t from bot_le) hA.compl (fun ω hω q hq y => by
        simp only [stopField,he q ⟨hq.1,hq.2.trans ht1⟩,indicator_of_notMem (show ω ∉ A from hω)]
        split <;> rfl)
  rw [integralUpTo_zero,integralUpTo_zero] at onA
  rw [integralUpTo_zero] at offA
  filter_upwards [onA,offA,Lp.coeFn_zero ℝ 2 P,
    Lp.coeFn_sub (integralUpTo W (h.stopField ht) a t)
      (integralUpTo W (k.stopField ht) b t)] with ω hx hy h0 hd
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw,← Pi.sub_apply,← hd,
      ← Strong.stopped_sub W h k pm rfl ht a b dm t]
    simpa only [h0,Pi.zero_apply,sub_zero] using hx hw
  rw [indicator_of_notMem hw,hy hw,h0]
  rfl

end DotCM.Fields
#check @DotCM.Fields.stop_below
#print axioms DotCM.Fields.stop_below
#check @DotCM.Fields.stopped_mask
#print axioms DotCM.Fields.stopped_mask
