import Unified.TailLocality
import Unified.TailJumpLocal
import Unified.TailCountable
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

open SheTheorem

theorem maximum_meas {M : ℝ≥0 → Ω → E} (hm : Adapted F M)
    (hc : ∀ ω, IsCadlag (fun t => M t ω)) (r T : ℝ≥0) : Measurable (maximum r T M) := by
  let N := fun t ω => M t ω - M (min r t) ω
  have hn : Adapted F N := fun t =>
    (hm t).sub ((hm (min r t)).mono (F.mono (min_le_right ..)) le_rfl)
  have he : maximum r T M = peak (size N) T := by
    rw [← maximum_after M r T]
    funext ω
    have hz : ∀ t ≤ r, N t ω = 0 := by
      intro t ht
      simp [N,min_eq_right ht]
    change maximum r T N ω = _
    simp only [maximum,hz r le_rfl,sub_zero,peak,size]
    apply le_antisymm
    · exact iSup₂_le fun s hs => le_iSup₂_of_le _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl
    · refine iSup₂_le fun s hs => ?_
      rcases le_total s r with h|h
      · simp [hz s h]
      · exact le_iSup₂_of_le (s:ℝ) ⟨h,hs⟩ (by simp)
  rw [he]
  exact peak_meas_cadlag hn (fun ω => (hc ω).sub (cadlag_min (hc ω) r)) T

def realPred (F : Filtration ℝ≥0 m) :=
  MeasurableSpace.comap (fun p : ℝ × Ω => (p.1.toNNReal,p.2)) F.predictable

theorem restrict_pred {K : ℝ → Ω → ℝ → E}
    (h : Measurable[(realPred F).prod (borel ℝ)] (fun p : (ℝ × Ω) × ℝ => K p.1.1 p.1.2 p.2)) :
    Pred F (fun t ω y => K t ω y) := by
  have hm : Measurable[F.predictable,realPred F] (fun p : ℝ≥0 × Ω => ((p.1:ℝ),p.2)) := by
    intro s hs
    obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    simp only [preimage_preimage,Function.comp_def,Real.toNNReal_coe,Prod.mk.eta]
    exact hA
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let : MeasurableSpace (ℝ × Ω) := realPred F
  exact h.comp ((hm.comp measurable_fst).prodMk measurable_snd)

theorem Pred.extend (h : Pred F H) :
    Measurable[(realPred F).prod (borel ℝ)] (fun p : (ℝ × Ω) × ℝ => H p.1.1.toNNReal p.1.2 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let : MeasurableSpace (ℝ × Ω) := realPred F
  have hm : Measurable (fun p : ℝ × Ω => (p.1.toNNReal,p.2)) := measurable_iff_comap_le.mpr le_rfl
  exact Measurable.comp h ((hm.comp measurable_fst).prodMk measurable_snd)

variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

open Classical in
def walshMap (W : WhiteNoise P F) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) : ℝ≥0 → Ω → E :=
  if h : Pred F H then
    if hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞ then
      (walsh_exists b W h hf).choose
    else 0
  else 0

theorem walshMap_spec (W : WhiteNoise P F) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    Walsh W b h hf (walshMap b W T H) := by
  simp only [walshMap,dite_eq_left h,dite_eq_left hf]
  exact (walsh_exists b W h hf).choose_spec

end Unified.Tail
