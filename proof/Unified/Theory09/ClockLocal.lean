import Unified.Theory09.ClockMartingale

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}



theorem massStop_cap (Y : Trajectory) {s T : ℝ≥0} (hs : s ≤ T) (L : ℕ) :
    massStop Y s L = min (massStop Y T L) s := by
  have cross {r : ℝ≥0} (h : (L:ℝ) < (Y r).mass) (t : ℝ≥0) : massStop Y t L ≤ r :=
    csInf_le (OrderBot.bddBelow _) (Or.inr h)
  refine le_antisymm (le_min ?_ (massStop_le ..)) ?_
  · apply le_csInf ⟨T,Or.inl rfl⟩
    rintro r (rfl|hr)
    · exact (massStop_le ..).trans hs
    · exact cross hr _
  · apply le_csInf ⟨s,Or.inl rfl⟩
    rintro r (rfl|hr)
    · exact min_le_right ..
    · exact (min_le_left ..).trans (cross hr _)

def additiveClock (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (L R : ℕ) (t : ℝ≥0) (ω : Ω) :=
  clockIncrement a γ X u R (massStop (fun s => X s ω) t L) ω

omit m in
theorem additiveClock_zero (a : Index) (γ : ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (L R : ℕ) : additiveClock a γ X u L R 0 = 0 := by
  funext ω
  rw [additiveClock,le_antisymm (massStop_le (fun s => X s ω) 0 L) (show (0:ℝ≥0) ≤ _ from bot_le),clock_zero]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem additive_local (S : LocalSolution D γ μ X u) (L R : ℕ) :
    Locally (fun Z => Martingale Z F P) F (additiveClock a γ X u L R) P := by
  let v := clockField γ u R
  obtain ⟨_,_,hi,_⟩ := S.equation _ (show Gaussian.IsTest (test R) from test_smooth R)
  refine ⟨_,costStop_localizes hi.predictable hi.localCost,fun n => ?_⟩
  let τ := costStop a v n
  let M := additiveClock a γ X u L R
  have he : stoppedProcess (fun s => {ω | (⊥ : WithTop ℝ≥0) < ↑(τ ω)}.indicator (M s))
      (fun ω => (τ ω : WithTop ℝ≥0)) =
      fun t ω => clockIncrement a γ X u R (min (doubleStop a v X n L n ω) t) ω := by
    funext t ω
    simp only [stoppedProcess,← WithTop.coe_min,min_comm t (τ ω)]
    have hm := massStop_cap (fun s => X s ω)
      ((min_le_left (τ ω) t).trans (costStop_le a v n ω)) L
    rw [← min_assoc] at hm
    by_cases h : 0 < τ ω
    · rw [indicator_of_mem (show ω ∈ {ω | (⊥ : WithTop ℝ≥0) < ↑(τ ω)} from
        WithTop.coe_lt_coe.mpr h)]
      change M (min (τ ω) t) ω = _
      unfold M additiveClock
      rw [hm]
      rfl
    · have h0 := le_antisymm (not_lt.mp h) (show (0:ℝ≥0) ≤ τ ω from bot_le)
      have ht0 : costStop a v n ω = 0 := h0
      simp [τ,doubleStop,ht0,clock_zero,M,additiveClock_zero]
  change Martingale (stoppedProcess
    (fun s => {ω | (⊥ : WithTop ℝ≥0) < ↑(τ ω)}.indicator (M s))
    (fun ω => (τ ω : WithTop ℝ≥0))) F P
  rw [he]
  exact capped_clock_martingale S n L R n

end Unified.Theory09
