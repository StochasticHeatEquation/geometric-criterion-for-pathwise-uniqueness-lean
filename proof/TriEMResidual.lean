import TriEMProject
import G19DualStage

open MeasureTheory Set Filter ProbabilityTheory SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle.Slab SHEUnified.Group19.Triangle
open Group02.RegDensity ClockRoot
open Unified.Stable Unified.Mild
open scoped NNReal ENNReal Topology Unified.Conv InnerProductSpace BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {T k : ℕ}
    {ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible δ.val γ}
    {I : ℝ≥0 → Test → Ω → ℝ}

open SHEUnified.Group19
open scoped Range

/-- Projection against the actual compactly supported smooth dual test.
The terminal random variables on both sides are integrable. -/
theorem marked_dual_project (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (st : Stage (.marked D) h k ν u v)
    (hm : MildAt (.marked D) h k T ν u v N)
    (hi : MarkTests D (amp h k u v) I)
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (q : ℚ) (hq : 0 < (q:ℝ)) (hT : (q:ℝ) ≤ (T:ℝ)) :
    Integrable (N T) P ∧ Integrable (rampAt I f.toBoundedContinuousFunction q) P ∧
      (∀ᵐ ω ∂P, ⟪dualTest f hf q,N T ω⟫_ℝ = rampAt I f.toBoundedContinuousFunction q ω) := by
  have hqt : (q:ℝ) ≤ ((T:ℝ≥0):ℝ) := by simpa using hT
  exact marked_stage_project hk hu st.predictable hm hi f.toBoundedContinuousFunction q hq hT
    (dualTest f hf q) (fun r y _ _ => dual_atom f hf (q:ℝ) T r hqt y)

/-- The actual time-averaged drift on path space is in L¹, with the
same initial pairing and the same signed compensated ramp. -/
theorem marked_drift_integrable (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (st : Stage (.marked D) h k ν u v)
    (hm : MildAt (.marked D) h k T ν u v N)
    (hi : MarkTests D (amp h k u v) I)
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (q : ℚ) (hq : 0 < (q:ℝ)) (hT : (q:ℝ) ≤ (T:ℝ)) :
    let R := fun ω => ∫ s in (0:ℝ)..(q:ℝ), driftResidual
      (pairing SHEClosed.Actual.PathSpace.read f.toBoundedContinuousFunction)
      (pairing SHEClosed.Actual.PathSpace.read (SHEClosed.Actual.second f hf)) (path v ω) s
    Integrable R P ∧
      (∀ᵐ ω ∂P, R ω = (q:ℝ) * (∫ y, f y ∂ν) + rampAt I f.toBoundedContinuousFunction q ω) := by
  intro R
  obtain ⟨_,hr,hp⟩ := marked_dual_project hk hu st hm hi f hf q hq hT
  have he : R =ᵐ[P] fun ω => (q:ℝ) * (∫ y, f y ∂ν) + rampAt I f.toBoundedContinuousFunction q ω := by
    filter_upwards [dual_stage hu hk st hm f hf hq.le hT,hp] with ω hd hw
    exact hd.trans (congrArg (_ + ·) hw)
  exact ⟨((integrable_const ((q:ℝ) * (∫ y, f y ∂ν))).add hr).congr he.symm,he⟩

/-- Discharge the entire marked RationalResidual for every subsequence and
every family of tests on the original marked PRM. No new selection is made. -/
theorem marked_rationalResidual {V : ℕ → Paths.Field Ω}
    (hu : Paths.PredictableField F.predictable u)
    (app : Approx (.marked D) h ν u V) (φ : ℕ → ℕ) :
    ∀ J : ℕ → ℝ≥0 → Test → Ω → ℝ,
      (∀ i, MarkTests D ((constants h).stageField (increasing φ i) u (V (φ i))) (J i)) →
      RationalResidual P ν (fun i => path (V (φ i))) (fun i f => rampAt (J i) f) := by
  intro J hJ
  apply dual_residual (j:=φ) hu app
  intro i f hf q hq T hT M hm
  exact (marked_dual_project (Nat.succ_pos _) hu (app (φ i)) hm (hJ i) f hf q hq hT).2.2

end SHEUnified.TriHeat
end
