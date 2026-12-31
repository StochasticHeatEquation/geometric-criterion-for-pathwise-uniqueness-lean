import CoarseExact.StopConsistency
import DotL11ExactInput

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1400000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

theorem cut_monotone (a : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :
    Monotone (fun n : ℕ => cut a T n ω) := by
  intro i j hij
  unfold cut ClockRoot.hit RootAux.first
  apply csInf_le_csInf (OrderBot.bddBelow _)
  · exact ⟨T,Or.inl rfl⟩
  · intro t ht
    exact ht.elim Or.inl (fun hh => Or.inr ⟨hh.1,(Nat.cast_le.mpr hij).trans hh.2⟩)

/-- The actual, unstopped compensated coarse exponential path, frozen at
the deterministic horizon. The localizer cuts this very function. -/
def ordinaryCompensated (r : Regularization α) (γ K e R δ : ℝ)
    (T : ℝ≥0) (X : Paths.Process Ω) (a : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) :=
  compensatedValue ((T:ℝ)+δ)
    (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (fun _ => T))
    (stoppedRate r γ K e R δ T X a (fun _ => T))
    ((T:ℝ)+δ-min t T) ω

theorem ordinary_stop_eq (a : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (n : ℕ) :
    compensatedValue ((T:ℝ)+δ)
      (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n))
      (stoppedRate r γ K e R δ T X a (cut a T n))
      ((T:ℝ)+δ-min t T) ω =
    ordinaryCompensated r γ K e R δ T X a (min t (cut a T n ω)) ω := by
  rw [compensated_stop_consistency t ω (cut_le a T n ω)]
  unfold ordinaryCompensated
  have hm : min (min t (cut a T n ω)) T = min t (cut a T n ω) :=
    min_eq_left ((min_le_right ..).trans (cut_le a T n ω))
  rw [hm]

/-- On the original unlocalized trajectory the integral of the signed
actual exponential drift has finite variation on the full given strip. -/
theorem ordinary_drift_integrable (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω) (Ioc δ ((T:ℝ)+δ)) := by
  have hp := (scheme_data sol).predictable
  have hi (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn
      (fun v => stoppedRate r γ K e R δ T X a (cut a T n) v ω) (Ioc δ ((T:ℝ)+δ)) :=
    (variation ok r hp hk he hd R T X n (rate_meas sol K e R δ T n)).mono (fun _ h => h.1)
  filter_upwards [ae_all_iff.mpr hi,exhausted sol T] with ω hi' he'
  obtain ⟨n,hn⟩ := he'.exists
  have hh : (fun v => stoppedRate r γ K e R δ T X a (cut a T n) v ω) =
      (fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω) := by
    funext v
    unfold stoppedRate Unified.Laplace30.Coarse.stoppedValue
    dsimp only
    rw [hn]
  rw [← hh]
  exact hi' n

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.cut_monotone
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_stop_eq
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_drift_integrable
