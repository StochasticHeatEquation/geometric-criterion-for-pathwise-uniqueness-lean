import Unified.Local16.RegBoundsActual

/- Differences use the original noise on the original filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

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

variable {H K : ℝ≥0 → Ω → ℝ → Conv.Space} {M N : ℝ≥0 → Ω → Conv.Space}

theorem integral_sub (j : d.Integral Conv.basis T H M) (l : d.Integral Conv.basis T K N)
    (p : Tail.Pred F (H-K)) (f : ∀ᵐ ω ∂P, Tail.clock a 0 T (H-K) ω ≠ ∞) :
    d.Integral Conv.basis T (H-K) (M-N) := by
  cases d with
  | white W =>
    obtain ⟨h,hf,hm,hc,he⟩ := j
    obtain ⟨k,kf,km,kc,ke⟩ := l
    refine ⟨p,f,hm.sub km,fun ω => (hc ω).sub (kc ω),?_⟩
    have hc' (i : Conv.indices) (t : ℝ≥0) : ∀ᵐ ω ∂P,
        Tail.gaussCoord W Conv.basis p f i t ω =
        Tail.gaussCoord W Conv.basis h hf i t ω - Tail.gaussCoord W Conv.basis k kf i t ω := by
      have eq : Tail.window 0 T (Tail.component Conv.basis (H-K) i) =
          Tail.window 0 T (Tail.component Conv.basis H i) -
          Tail.window 0 T (Tail.component Conv.basis K i) := by
        funext s ω y
        simp only [Tail.window,Tail.component,Pi.sub_apply,inner_sub_right]
        split_ifs <;> simp
      filter_upwards [walsh_local_sub W ((Tail.component_pred Conv.basis h i).timeWindow 0 T)
        ((Tail.component_pred Conv.basis k i).timeWindow 0 T)
        ((Tail.component_pred Conv.basis p i).timeWindow 0 T) eq
        (Tail.gaussCoord_local Conv.basis hf i) (Tail.gaussCoord_local Conv.basis kf i)
        (Tail.gaussCoord_local Conv.basis f i) t] with ω hw
      unfold Tail.gaussCoord
      rw [hw,mul_sub]
    filter_upwards [he,ke,ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
      hc' i (TopologicalSpace.denseSeq ℝ≥0 n)] with ω hω kω eω i t
    have ht := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
      (Tail.gaussCoord_continuous W Conv.basis p f i ω)
      ((Tail.gaussCoord_continuous W Conv.basis h hf i ω).sub
        (Tail.gaussCoord_continuous W Conv.basis k kf i ω)) (funext (eω i))
    simp only [Pi.sub_apply,inner_sub_right,hω,kω]
    exact (congrFun ht t).symm
  | @marked δ D =>
    change Tail.Jump Conv.basis D H 0 T univ M at j
    change Tail.Jump Conv.basis D K 0 T univ N at l
    refine ⟨j.1.sub l.1,fun ω => (j.2.1 ω).sub (l.2.1 ω),fun i => ?_⟩
    have he := (j.2.2 i).sub (l.2.2 i)
    have hs : Stable.markedSlice (fun ω s y => Tail.component Conv.basis (H-K) i s ω y) 0 T univ =
        Stable.markedSlice (fun ω s y => Tail.component Conv.basis H i s ω y) 0 T univ -
        Stable.markedSlice (fun ω s y => Tail.component Conv.basis K i s ω y) 0 T univ := by
      funext z
      simp only [Stable.markedSlice,Set.indicator,Tail.component,Pi.sub_apply,inner_sub_right]
      split_ifs <;> simp [sub_mul]
    simp only [hs,Pi.sub_apply,inner_sub_right]
    exact he

end Unified.Local16.Strong
