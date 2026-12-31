import Unified.ResolveConditionGrid

/-! Transport the local Walsh integral through the event inclusion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift.Condition
open Unified.Shift.Transport (μ)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : Set Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    (W : WhiteNoise P F) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)

theorem compare (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (μ P))
    (hg : MemLp (zeroExtendField (fun t ω => H t ω.val)) 2 (μ (conditioned hB hp))) :
    (fun ω => (predictableIntegral W h hf : Ω → ℝ) ω.val) =ᵐ[conditioned hB hp]
      (predictableIntegral (conditionWhite W hB hp) (white_pred hB h) hg : B → ℝ) := by
  have he : hf.toLp _ ∈ closure (range (GridRep.field (P := P) (F := F))) := h.mem_closure hf
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp he
  choose a ha using hz
  have ht : Tendsto (fun n => (a n).field) atTop (𝓝 (hf.toLp _)) := by simpa only [ha] using hlim
  have heq : fieldMap hB hp (hf.toLp _) = hg.toLp _ :=
    pull_class (ENNReal.inv_ne_top.mpr hp) (WhiteTransport.field_dom (cond_dom P B))
      (spaceTime_map hB hp) hf hg
  have ht' : Tendsto (fun n => (grid hB hp (a n)).field) atTop (𝓝 (hg.toLp _)) := by
    simp_rw [← grid_field,← heq]
    exact ((fieldMap hB hp).continuous.tendsto _).comp ht
  have hx := WhiteTransport.grid_limit W (h.mem_closure hf) ht
  have hy := WhiteTransport.grid_limit (conditionWhite W hB hp)
    ((white_pred hB h).mem_closure hg) ht'
  have eq : valueMap hB hp (predictableIntegral W h hf) =
      predictableIntegral (conditionWhite W hB hp) (white_pred hB h) hg := by
    refine tendsto_nhds_unique ?_ hy
    simp_rw [← grid_value hB hp W]
    exact ((valueMap hB hp).continuous.tendsto _).comp hx
  rw [← eq]
  exact (pull_ae (ENNReal.inv_ne_top.mpr hp) (cond_dom P B) (conditioned_preserving hB hp) _).symm

variable [F.IsComplete P] [F.IsRightContinuous]

theorem compare_local (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂conditioned hB hp, ∀ t, localIntegral W h hl t ω.val =
      localIntegral (conditionWhite W hB hp) (white_pred hB h) (white_local hB hp hl) t ω := by
  let V := conditionWhite W hB hp
  have k := white_pred hB h
  have kl := white_local hB hp hl
  have he (t : ℝ≥0) : ∀ᵐ ω ∂conditioned hB hp,
      localIntegral W h hl t ω.val = localIntegral V k kl t ω := by
    have hs (n : ℕ) :
        (fun ω => (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
          (h.memLp_energyStop n) t : Ω → ℝ) ω.val) =ᵐ[conditioned hB hp]
        (integralUpTo V (k.stopField (k.isStoppingTime_energyStop n))
          (k.memLp_energyStop n) t : B → ℝ) :=
      compare W hB hp ((h.stopField (h.isStoppingTime_energyStop n)).timeWindow 0 t)
        (timeWindow_memLp (h.memLp_energyStop n) 0 t)
        (timeWindow_memLp (k.memLp_energyStop n) 0 t)
    filter_upwards [(kl.isLocalizingSequence k).tendsto_top,ae_all_iff.mpr hs,
      conditioned_ae hB hp (ae_all_iff.mpr fun n => (localIntegral_spec W h hl).1.2 n t),
      ae_all_iff.mpr fun n => (localIntegral_spec V k kl).1.2 n t] with ω hw hi hu hj
    obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have heq := (hu n).trans ((hi n).trans (hj n).symm)
    have hn' : (t : WithTop ℝ≥0) ≤ energyStop H n ω.val := hn.le
    rw [stoppedProcess_eq_of_le hn',stoppedProcess_eq_of_le hn.le] at heq
    exact heq
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq ℝ≥0 n)] with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W h hl).1.1 ω.val) ((localIntegral_spec V k kl).1.1 ω) (funext hw))

end Unified.Shift.Condition
