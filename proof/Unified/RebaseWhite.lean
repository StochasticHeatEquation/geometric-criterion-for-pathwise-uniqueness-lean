import Unified.RebaseWhiteLocal
import Unified.RebaseSpace
import Unified.RenewIterateWhite

/-! A change of probability by the initial information preserves the same
Gaussian noise observations and the local Walsh integral. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : Set Ω} (W : WhiteNoise P F)

/-- Removing the time-zero slice is invisible to each observation.
Agreement on rectangles suffices and avoids any simultaneous choice over all sets. -/
theorem white_box_zero (A : NoiseSet) : W.value A =ᵐ[P] W.value (box 0 A) := by
  refine white_ext W (white W 0) ?_ A
  intro D s t _
  change W.value _ =ᵐ[P] W.value (box 0 (D.rectangle s t))
  rw [box_rectangle,zero_add,zero_add]

theorem rebase_white_law (hB : MeasurableSet[F 0] B)
    {n : ℕ} (A : Fin n → NoiseSet) (c : Fin n → ℝ) :
    (reweight P B).map (fun ω => ∑ i, c i * W.value (A i) ω) =
      P.map (fun ω => ∑ i, c i * W.value (A i) ω) := by
  let Y := fun ω => ∑ i, c i * W.value (box 0 (A i)) ω
  have he : (fun ω => ∑ i, c i * W.value (A i) ω) =ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr fun i => white_box_zero W (A i)] with ω hw
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hw i)
  have hm : Measurable Y :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
  have hf : Measurable[futureNoise W.value 0] Y := by
    let : MeasurableSpace Ω := futureNoise W.value 0
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.mul measurable_const
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun D : laterBox 0 => MeasurableSpace.comap (W.value D.val) inferInstance)
      ⟨_,box_after 0 (A i)⟩
  have hq := (Measure.absolutelyContinuous_of_le_smul (reweight_le P B)).ae_eq he
  rw [Measure.map_congr hq,Measure.map_congr he]
  exact rebase_law hB hm (indep_of_indep_of_le (W.future 0) le_rfl hf.comap_le)

def rebaseWhite (hB : MeasurableSet[F 0] B) : WhiteNoise (reweight P B) F where
  value := W.value
  measurable := W.measurable
  past := W.past
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n A c
    exact ⟨v,hv,(rebase_white_law W hB A c).trans he⟩
  future t := rebase_indep hB
    (iSup_le fun A : laterBox t => (W.measurable A.val).comap_le) (W.future t)

variable [F.IsComplete P] [F.IsRightContinuous] {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem rebase_white_integral (hB : MeasurableSet[F 0] B)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂reweight P B, ∀ t, localIntegral W h hl t ω =
      localIntegral (rebaseWhite W hB) h (white_local_mono (by norm_num) (reweight_le P B) hl) t ω :=
  compare_white_integral W (rebaseWhite W hB) le_rfl (by norm_num) (reweight_le P B) rfl h hl

end Unified.Shift
