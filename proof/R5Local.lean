import R5Stopped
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

theorem local_mask_sub_at (h : PredictableField F H) (k : PredictableField F K)
    (g : PredictableField F G) (hA : MeasurableSet[F 0] A)
    (hH : LocallySquareIntegrable P H) (hK : LocallySquareIntegrable P K)
    (hG : LocallySquareIntegrable P G) {t : ℝ≥0} (ht1 : t ≤ 1)
    (he : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ ω y,
      G s ω y = A.indicator (fun v => H s v y - K s v y) ω) :
    ∀ᵐ ω ∂P, localIntegral W g hG t ω =
      A.indicator (fun v => localIntegral W h hH t v - localIntegral W k hK t v) ω := by
  let τ := fun (n : ℕ) ω => min (energyStop H n ω) (min (energyStop K n ω) (energyStop G n ω))
  have cut (n) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ n ω → localIntegral W g hG t ω =
      A.indicator (fun v => localIntegral W h hH t v - localIntegral W k hK t v) ω := by
    have ht : IsStoppingTime F (τ n) :=
      (h.isStoppingTime_energyStop n).min
        ((k.isStoppingTime_energyStop n).min (g.isStoppingTime_energyStop n))
    have a := stop_below (P:=P) h ht (n:=n) (fun ω => min_le_left _ _)
    have b := stop_below (P:=P) k ht (n:=n) (fun ω => (min_le_right _ _).trans (min_le_left _ _))
    have c := stop_below (P:=P) g ht (n:=n) (fun ω => (min_le_right _ _).trans (min_le_right _ _))
    filter_upwards [localIntegral_agrees_stop W h hH ht a t,
      localIntegral_agrees_stop W k hK ht b t,localIntegral_agrees_stop W g hG ht c t,
      stopped_mask W h k g hA ht a b c ht1 he] with ω ha hb hc hd hw
    rw [hc hw,hd]
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω,indicator_of_mem hω,ha hw,hb hw]
    simp [hω]
  filter_upwards [(hH.isLocalizingSequence h).tendsto_top,(hK.isLocalizingSequence k).tendsto_top,
    (hG.isLocalizingSequence g).tendsto_top,ae_all_iff.mpr cut] with ω hx hy hz hω
  obtain ⟨n,hn,hm,ho⟩ := ((hx.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).and
    ((hy.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).and
      (hz.eventually (lt_mem_nhds (WithTop.coe_lt_top t))))).exists
  exact hω n (le_min hn.le (le_min hm.le ho.le))

open TopologicalSpace
theorem local_mask_sub (h : PredictableField F H) (k : PredictableField F K)
    (g : PredictableField F G) (hA : MeasurableSet[F 0] A)
    (hH : LocallySquareIntegrable P H) (hK : LocallySquareIntegrable P K)
    (hG : LocallySquareIntegrable P G)
    (he : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ ω y,
      G s ω y = A.indicator (fun v => H s v y - K s v y) ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), localIntegral W g hG t ω =
      A.indicator (fun v => localIntegral W h hH t v - localIntegral W k hK t v) ω := by
  filter_upwards [ae_all_iff.mpr fun n => local_mask_sub_at W h k g hA hH hK hG
      (min_le_right (denseSeq ℝ≥0 n) 1) he] with ω hw
  have u : Continuous (fun t : ℝ≥0 => min t 1) := continuous_id.min continuous_const
  have d : Continuous (fun t => A.indicator (fun v => localIntegral W h hH (min t 1) v -
      localIntegral W k hK (min t 1) v) ω) := by
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]
      exact (((localIntegral_spec W h hH).1.1 ω).comp u).sub
        (((localIntegral_spec W k hK).1.1 ω).comp u)
    simp only [indicator_of_notMem hω]
    exact continuous_const
  have e := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    (((localIntegral_spec W g hG).1.1 ω).comp u) d (funext hw)
  intro t ht
  simpa only [Function.comp_apply,min_eq_left ht] using congrFun e t

end DotCM.Fields
#check @DotCM.Fields.local_mask_sub_at
#print axioms DotCM.Fields.local_mask_sub_at
#check @DotCM.Fields.local_mask_sub
#print axioms DotCM.Fields.local_mask_sub
