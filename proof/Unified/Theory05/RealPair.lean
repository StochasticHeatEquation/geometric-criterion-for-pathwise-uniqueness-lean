import Unified.Theory05.RealClock

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)


theorem Joint.exponentials {B : Fin d → NoiseSet}
    (h : Joint W B K (localIntegral W p l)) (reg : ContinuousEnergy F P) (hi : RealIto F P)
    (T : ℝ≥0) :
    PairLocal (cap (likelihood W p l) T) (cap (doubled W p l) T) F P := by
  let X := localIntegral W p l
  have hX := localIntegral_spec W p l
  have hq : energy K 0 = 0 := by funext ω; simp [energy,pathEnergy]
  have ha : Adapted F (energy K) := fun t => (p.measurable_pathEnergy t).ennreal_toReal
  have hr : ∀ᵐ ω ∂P, Monotone (fun t => energy K t ω) ∧
      Continuous (fun t => energy K t ω) := by
    filter_upwards [reg p l,ae_all_iff.mpr (fun n : ℕ => l n)] with ω hc hf
    refine ⟨fun s t hst => ?_,hc⟩
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hf n) (pathEnergy_mono K ω hn.le))
      (pathEnergy_mono K ω hst)
  obtain ⟨σ,hσ,hj⟩ := h
  have hs : Locally (fun Z => Martingale Z F P) F (fun t ω => X t ω ^ 2 - energy K t ω) P := by
    apply local_zero hσ _ (fun n => (hj n).2.1)
    funext ω
    simp [hX.2.1,hq]
  let r (i : Fin 2) : ℝ := if i = 0 then 1 else 2
  obtain ⟨τ,hτ,hm⟩ := hi X (energy K) hX.2.1 hq
    (fun t => (hX.2.2.1 t).measurable) ha (ae_of_all _ hX.1.1) hr hX.2.2.2.1 hs T 2
    (fun i => modeTest (r i))
  have hz : (modeTest (r 0)).correct X (energy K) = likelihood W p l := by
    rw [real_cancel]
    funext t ω
    simp [r,mode,likelihood,X]
  have hy : (modeTest (r 1)).correct X (energy K) = doubled W p l := by
    rw [real_cancel]
    funext t ω
    simp [r,mode,doubled,X]
    ring
  refine ⟨τ,hτ,fun n => ?_⟩
  rw [← hz,← hy]
  exact ⟨hm n 0,hm n 1⟩

#print axioms Joint.exponentials
end Theory05.Walsh
