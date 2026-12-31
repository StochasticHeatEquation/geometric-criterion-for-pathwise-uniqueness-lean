import Unified.LinearInputs16.WalshLine

/- Scalar localization proof from Unified.Local16.StrongDifference
   at 710c9d1d7023860bcb9dbc8a03c49385810d5163, moved to its own namespace
   so no regularity theory for nonlinear equations enters this build. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
namespace OrderChain.Local
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]

section Scalar
variable {H K G : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stopped_sub (h : PredictableField F H) (k : PredictableField F K)
    (g : PredictableField F G) (he : G = H - K)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (hH : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)))
    (hK : MemLp (zeroExtendField (stopField τ K)) 2 (volume.prod (P.prod volume)))
    (hG : MemLp (zeroExtendField (stopField τ G)) 2 (volume.prod (P.prod volume)))
    (t : ℝ≥0) :
    integralUpTo W (g.stopField ht) hG t = integralUpTo W (h.stopField ht) hH t -
      integralUpTo W (k.stopField ht) hK t := by
  unfold integralUpTo predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp hG 0 t).toLp _ =
    (timeWindow_memLp hH 0 t).toLp _ - (timeWindow_memLp hK 0 t).toLp _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [zeroExtendField,timeWindow,stopField,he,Pi.sub_apply]
  split_ifs <;> simp

theorem walsh_local_sub (h : PredictableField F H) (k : PredictableField F K)
    (g : PredictableField F G) (he : G = H - K)
    (hH : LocallySquareIntegrable P H) (hK : LocallySquareIntegrable P K)
    (hG : LocallySquareIntegrable P G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, localIntegral W g hG t ω =
      localIntegral W h hH t ω - localIntegral W k hK t ω := by
  have cut (n : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ min (energyStop H n ω) (energyStop K n ω) →
      localIntegral W g hG t ω =
        localIntegral W h hH t ω - localIntegral W k hK t ω := by
    let τ := fun ω => min (energyStop H n ω) (energyStop K n ω)
    have ht : IsStoppingTime F τ :=
      (h.isStoppingTime_energyStop n).min (k.isStoppingTime_energyStop n)
    have a : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
      have hs : stopField τ H = stopField (energyStop K n) (stopField (energyStop H n) H) := by
        funext s ω y
        simp only [τ,stopField,le_min_iff]
        split_ifs <;> first | rfl | grind
      rw [hs]
      exact stopField_memLp (k.isStoppingTime_energyStop n) (h.memLp_energyStop n)
    have b : MemLp (zeroExtendField (stopField τ K)) 2 (volume.prod (P.prod volume)) := by
      have hs : stopField τ K = stopField (energyStop H n) (stopField (energyStop K n) K) := by
        funext s ω y
        simp only [τ,stopField,le_min_iff]
        split_ifs <;> first | rfl | grind
      rw [hs]
      exact stopField_memLp (h.isStoppingTime_energyStop n) (k.memLp_energyStop n)
    have cG : MemLp (zeroExtendField (stopField τ G)) 2 (volume.prod (P.prod volume)) := by
      have hs : stopField τ G = stopField τ H - stopField τ K := by
        funext s ω y
        simp only [stopField,he,Pi.sub_apply]
        split_ifs <;> simp
      rw [hs,Gaussian.TailWalsh.extend_sub]
      exact a.sub b
    filter_upwards [Gaussian.localIntegral_agrees_stop W h hH ht a t,
      Gaussian.localIntegral_agrees_stop W k hK ht b t,
      Gaussian.localIntegral_agrees_stop W g hG ht cG t,
      Lp.coeFn_sub (integralUpTo W (h.stopField ht) a t)
        (integralUpTo W (k.stopField ht) b t)] with ω ha hb hc hd hw
    rw [hc hw,ha hw,hb hw,stopped_sub W h k g he ht a b cG t,hd,Pi.sub_apply]
  filter_upwards [(hH.isLocalizingSequence h).tendsto_top,
    (hK.isLocalizingSequence k).tendsto_top,ae_all_iff.mpr cut] with ω hx hy hω
  obtain ⟨n,hn,hm⟩ := ((hx.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).and
    (hy.eventually (lt_mem_nhds (WithTop.coe_lt_top t)))).exists
  exact hω n (le_min hn.le hm.le)
end Scalar
end OrderChain.Local
