import Unified.L15Boundary.PhysicalInputs
import Unified.L15Boundary.FlagApplication

/-! The sole lower estimate needed for the two detection sums. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (Right FixedPull simultaneous)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k c C c₂ C₂ p₀ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : ℝ≥0 → Ω → E} {sol : Family E} {μ : State}
    {L : Laws E} {ρ : Measure E} {f : Reader E}
    {α γ ξ R : ℝ} {reg : Fixed α}

def LowerAt (p : Trial P F q H a K A h) (X : Paths.Process Ω) (θ : Ω → Ω)
    (c C c₂ : ℝ) : Prop :=
  let S := elapsed p X θ id c C (2-p.t)
  let I := S.indicator (fun _ => (1:ℝ))
  MeasurableSet[F 2] S ∧
    ∀ᵐ w ∂P, c₂ * gapAt p.cut X p.t θ id 0 w ≤ P[I | F p.t] w

theorem Transferred.lowerAt (out : Transferred p X θ id c C c₂ C₂) :
    LowerAt p X θ c C c₂ := by
  let G := Shift.filtration (τ := fun _ => p.t) (at_stop F p.t)
  have dur : (((2:ℝ≥0)-p.t : ℝ≥0) : ℝ) ∈ Icc (1/2:ℝ) (3/4) := by
    rw [NNReal.coe_sub p.time]
    simpa using p.duration
  have obs : G (2-p.t) = F 2 :=
    (Shift.const F p.t (2-p.t)).trans (by rw [add_tsub_cancel_of_le p.time])
  have start : G 0 = F p.t := (Shift.const F p.t 0).trans (by rw [add_zero])
  obtain ⟨me,hb⟩ := out (2-p.t) dur
  refine ⟨?_,?_⟩
  · rw [← obs]
    exact me
  · rw [← start]
    exact hb.mono fun _ hw => hw.1

theorem ExitData.read_lower [F.IsComplete P] (exit : ExitData p X θ id δ b)
    (hc : 0 < c) (hh : 0 < h) (out : LowerAt p X θ c C c₂) :
    MeasurableSet (p.success c C) ∧
    ∀ᵐ w ∂P, c₂ * p.M p.t w ≤ P[p.hit c C | F p.t] w := by
  let S := elapsed p X θ id c C (2-p.t)
  let I := S.indicator (fun _ => (1:ℝ))
  have same := exit.same_event c C
  have mS : MeasurableSet[F 2] S := out.1
  have mr : MeasurableSet[F 2] (p.survives c C) := by
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) mS
    exact same
  have indicators : p.raw c C =ᵐ[P] I := by
    filter_upwards [same] with w eq
    by_cases on : w ∈ p.survives c C
    · have hit : w ∈ S := eq.mp on
      rw [Trial.raw,indicator_of_mem on]
      exact (indicator_of_mem hit (fun _ => (1:ℝ))).symm
    · have miss : w ∉ S := mt eq.mpr on
      rw [Trial.raw,indicator_of_notMem on]
      exact (indicator_of_notMem miss (fun _ => (1:ℝ))).symm
  have agree : P[p.hit c C | F p.t] =ᵐ[P] P[I | F p.t] :=
    condExp_congr_ae ((p.same_indicator hc hh exit.off C).trans indicators)
  refine ⟨(F.le p.t _ p.mc).inter (F.le 2 _ mr),?_⟩
  filter_upwards [agree,exit.matching,out.2] with w eq mass lb
  have m0 := mass 0 bot_le
  rw [zero_add] at m0
  rw [m0,eq]
  exact lb

theorem ExitData.end_gain (exit : ExitData p X θ id δ b)
    (hc : 0 < c) (hH : 0 < H) (hh : 0 < h) (C : ℝ) :
    ∀ᵐ w ∂P, p.hit c C w = 1 →
      c * (1/2:ℝ)^H ≤ total (X 2 (θ w)) - total (X 2 w) := by
  have ht : (2:ℝ≥0) ∈ Icc p.t 2 := ⟨p.time,le_rfl⟩
  filter_upwards [exit.matching,p.dom 2 ht] with w matchMass dom hit
  have on : w ∈ p.cut := by
    by_contra out
    have miss : w ∉ p.success c C := fun s => out s.1
    rw [Trial.hit,indicator_of_notMem miss] at hit
    exact zero_ne_one hit
  have mass := matchMass (2-p.t) le_rfl
  rw [tsub_add_cancel_of_le p.time] at mass
  simp only [gapAt,afterCut,indicator_of_mem on,id_eq,add_tsub_cancel_of_le p.time] at mass
  have len : (1/2 : ℝ) ≤ h + ((2:ℝ≥0) : ℝ) - p.t := by
    norm_num
    linarith [p.tx.2.1]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) len hH.le)
    hc.le).trans ((p.low ht hit).trans (dom.trans_eq mass))

end SHEUnified.PairFive.Restart
