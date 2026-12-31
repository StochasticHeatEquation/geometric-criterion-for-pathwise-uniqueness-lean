import Unified.L15Boundary.StopCover

/-! Compare two true stopped martingales without assuming path regularity
of the unstopped pairing. They have the same integral on the cut and
coincide off the event that the first stop strictly precedes the second. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Stops
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s T : ℝ≥0} {A : Set Ω}
    {τ σ : Ω → WithTop ℝ≥0} {X M : ℝ≥0 → Ω → ℝ}


theorem stopped_cut (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (start : ∀ x, (s : WithTop ℝ≥0) ≤ τ x)
    (small : Martingale (fun t : Icc s T => stoppedProcess X τ t.val) (interval F s T) P) :
    (∫ x in A, X s x ∂P) = ∫ x in A, stoppedProcess X τ T x ∂P := by
  let a : Icc s T := ⟨s,le_rfl,time⟩
  let b : Icc s T := ⟨T,time,le_rfl⟩
  have eq : stoppedProcess X τ s = X s :=
    funext fun x => stoppedProcess_eq_of_le (start x)
  have e := small.setIntegral_eq (show a ≤ b from time) (s := A) ma
  change (∫ x in A, stoppedProcess X τ s x ∂P) = ∫ x in A, stoppedProcess X τ T x ∂P at e
  rwa [eq] at e

theorem gap_later (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (start : ∀ x, (s : WithTop ℝ≥0) ≤ τ x)
    (ht : IsStoppingTime F τ) (hu : IsStoppingTime F σ)
    (big : Martingale (fun t : Icc s T => stoppedProcess X σ t.val) (interval F s T) P)
    (upper : Martingale (fun t : Icc s T => M t.val) (interval F s T) P)
    (dom : ∀ t ∈ Icc s T, X t ≤ᵐ[P] M t) :
    (∫ x in gap A T τ σ, stoppedProcess X σ T x ∂P) ≤ ∫ x in gap A T τ σ, M T x ∂P := by
  let b : Icc s T := ⟨T,time,le_rfl⟩
  rw [gap_cover start]
  refine observed_union (F := F) (t := TopologicalSpace.denseSeq ℝ≥0)
    (big.integrable b) (upper.integrable b) (fun _ => window_meas ma ht hu _) ?_
  intro i D md sub
  let t := TopologicalSpace.denseSeq ℝ≥0 i
  by_cases ok : t ∈ Icc s T
  · let a : Icc s T := ⟨t,ok⟩
    have e₁ : (∫ x in D, stoppedProcess X σ t x ∂P) =
        ∫ x in D, stoppedProcess X σ T x ∂P :=
      big.setIntegral_eq (show a ≤ b from ok.2) (s := D) md
    have e₂ : (∫ x in D, M t x ∂P) = ∫ x in D, M T x ∂P :=
      upper.setIntegral_eq (show a ≤ b from ok.2) (s := D) md
    rw [← e₁,← e₂]
    refine integral_mono_ae (big.integrable a).integrableOn
      (upper.integrable a).integrableOn ?_
    filter_upwards [ae_restrict_mem (F.le t _ md),ae_restrict_of_ae (dom t ok)] with x mem le
    have h : x ∈ window A s T τ σ t := sub mem
    rw [window,ite_eq_left ok] at h
    change stoppedProcess X σ t x ≤ M t x
    rwa [stoppedProcess_eq_of_le h.2]
  · have empty : D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hh : x ∈ window A s T τ σ t := sub hx
      simpa [window,ok] using hh
    simp [empty]

theorem gap_earlier (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (start : ∀ x, (s : WithTop ℝ≥0) ≤ τ x)
    (ht : IsStoppingTime F τ) (hu : IsStoppingTime F σ)
    (order : τ ≤ σ)
    (small : Martingale (fun t : Icc s T => stoppedProcess X τ t.val) (interval F s T) P)
    (big : Martingale (fun t : Icc s T => stoppedProcess X σ t.val) (interval F s T) P)
    (upper : Martingale (fun t : Icc s T => M t.val) (interval F s T) P)
    (dom : ∀ t ∈ Icc s T, X t ≤ᵐ[P] M t) :
    (∫ x in gap A T τ σ, stoppedProcess X τ T x ∂P) ≤ ∫ x in gap A T τ σ, M T x ∂P := by
  let b : Icc s T := ⟨T,time,le_rfl⟩
  have mg : MeasurableSet (gap A T τ σ) := gap_meas ma ht hu start
  have sub : gap A T τ σ ⊆ A := fun _ h => h.1
  have same : (∫ x in A \ gap A T τ σ, stoppedProcess X τ T x ∂P) =
      ∫ x in A \ gap A T τ σ, stoppedProcess X σ T x ∂P := by
    apply setIntegral_congr_fun ((F.le _ _ ma).diff mg)
    intro x hx
    have le : min (T : WithTop ℝ≥0) (σ x) ≤ τ x :=
      le_of_not_gt fun h => hx.2 ⟨hx.1,h⟩
    have eq : min (T : WithTop ℝ≥0) (τ x) = min (T : WithTop ℝ≥0) (σ x) :=
      le_antisymm (min_le_min_left _ (order x)) (le_min (min_le_left ..) le)
    simp only [stoppedProcess,eq]
  rw [setIntegral_sdiff mg (small.integrable b).integrableOn sub,
      setIntegral_sdiff mg (big.integrable b).integrableOn sub,
      ← stopped_cut time ma start small,
      ← stopped_cut time ma (fun x => (start x).trans (order x)) big] at same
  have e := sub_right_inj.mp same
  rw [e]
  exact gap_later time ma start ht hu big upper dom

end SHEUnified.PairFive.Stops
