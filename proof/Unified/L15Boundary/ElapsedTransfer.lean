import Unified.L15Boundary.ExitMass

/-! The interface is the displayed conclusion of success-transfer in
the shifted filtration, prior to specializing the observation duration. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b c C c₂ C₂ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {d : Trial P F q H a K A h}

def elapsed (d : Trial P F q H a K A h) (X : Paths.Process Ω) (θ η : Ω → Ω)
    (c C : ℝ) (u : ℝ≥0) : Set Ω :=
  {w | ∀ v : ℝ≥0, v ≤ u → c * (h + v)^H ≤ d.mass (v+d.t) w ∧
    gapAt d.cut X d.t θ η v w ≤ C}

/-- Output to be specialized from the upstream estimate on these
physical restarts. Only its elapsed-time variables occur here. -/
def Transferred (d : Trial P F q H a K A h) (X : Paths.Process Ω) (θ η : Ω → Ω)
    (c C c₂ C₂ : ℝ) : Prop :=
  let G := Shift.filtration (τ := fun _ => d.t) (at_stop F d.t)
  ∀ u : ℝ≥0, (u:ℝ) ∈ Icc (1/2:ℝ) (3/4) →
    let S := elapsed d X θ η c C u
    let I := S.indicator (fun _ => (1:ℝ))
    MeasurableSet[G u] S ∧ ∀ᵐ w ∂P,
      c₂ * gapAt d.cut X d.t θ η 0 w ≤ P[I | G 0] w ∧
      P[I | G 0] w ≤ C₂ * gapAt d.cut X d.t θ η 0 w

/-- This is exactly the one-label requirement of Stage.paper. -/
def ReadAt (d : Trial P F q H a K A h) (c C c₂ C₂ : ℝ) : Prop :=
  (∀ᵐ w ∂P, w ∉ d.cut → d.M d.t w = 0) ∧ MeasurableSet (d.survives c C) ∧
    ∀ᵐ w ∂P, c₂ * d.M d.t w ≤ P[d.raw c C | F d.t] w ∧
      P[d.raw c C | F d.t] w ≤ C₂ * d.M d.t w

theorem ExitData.same_event (e : ExitData d X θ η δ b) (c C : ℝ) :
    ∀ᵐ w ∂P, w ∈ d.survives c C ↔ w ∈ elapsed d X θ η c C (2-d.t) := by
  filter_upwards [e.matching] with w hw
  constructor
  · intro h v hv
    exact ⟨(h v hv).1,(hw v hv).symm.trans_le (h v hv).2⟩
  · intro h v hv
    exact ⟨(h v hv).1,(hw v hv).trans_le (h v hv).2⟩

private theorem complete_set (F : Filtration ℝ≥0 m) [F.IsComplete P] {S T : Set Ω}
    (ht : MeasurableSet T) (e : ∀ᵐ w ∂P, w ∈ S ↔ w ∈ T) : MeasurableSet S := by
  have x : P (S \ T) = 0 := by
    exact measure_eq_zero_iff_ae_notMem.mpr (e.mono fun _ hw pair => pair.2 (hw.mp pair.1))
  have y : P (T \ S) = 0 := by
    exact measure_eq_zero_iff_ae_notMem.mpr (e.mono fun _ hw pair => pair.2 (hw.mpr pair.1))
  have mx := F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) x 0)
  have my := F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) y 0)
  have eq : S = (T \ (T \ S)) ∪ (S \ T) := by
    ext w
    by_cases s : w ∈ S <;> by_cases t : w ∈ T <;> simp [s,t]
  rw [eq]
  exact (ht.diff my).union mx

theorem ExitData.read [F.IsComplete P] (e : ExitData d X θ η δ b)
    (out : Transferred d X θ η c C c₂ C₂) : ReadAt d c C c₂ C₂ := by
  let G := Shift.filtration (τ := fun _ => d.t) (at_stop F d.t)
  let u := (2:ℝ≥0) - d.t
  have dur : (u:ℝ) ∈ Icc (1/2:ℝ) (3/4) := by
    change (((2:ℝ≥0)-d.t : ℝ≥0) : ℝ) ∈ Icc (1/2:ℝ) (3/4)
    rw [NNReal.coe_sub d.time]
    simpa using d.duration
  let S := elapsed d X θ η c C u
  let I := S.indicator (fun _ => (1:ℝ))
  have start : G 0 = F d.t := (Shift.const F d.t 0).trans (by rw [add_zero])
  have me : MeasurableSet S := G.le u _ (out u dur).1
  have same := e.same_event c C
  have indicators : d.raw c C =ᵐ[P] I := by
    filter_upwards [same] with w eq
    by_cases hit : w ∈ d.survives c C
    · have raw : w ∈ S := eq.mp hit
      rw [Trial.raw,indicator_of_mem hit]
      exact (indicator_of_mem raw (fun _ => (1:ℝ))).symm
    · have raw : w ∉ S := mt eq.mpr hit
      rw [Trial.raw,indicator_of_notMem hit]
      exact (indicator_of_notMem raw (fun _ => (1:ℝ))).symm
  have agree : P[d.raw c C | F d.t] =ᵐ[P] P[I | G 0] := by
    rw [start]
    exact condExp_congr_ae indicators
  refine ⟨e.off,complete_set F me same,?_⟩
  filter_upwards [agree,e.matching,(out u dur).2] with w eq mass bound
  have m0 := mass 0 bot_le
  rw [zero_add] at m0
  rw [m0,eq]
  exact bound

end SHEUnified.PairFive.Restart
