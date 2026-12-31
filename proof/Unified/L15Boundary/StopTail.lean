import Unified.L15Boundary.StopGap

/-! The martingale on the later stop pays the entire terminal contribution
on the strictly earlier stop. Let the later stop exhaust the endpoint.
The resulting tail is bounded by the integral of one fixed integrable
random variable, even though the localizing times need not be discrete. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Stops
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s T : ℝ≥0} {A : Set Ω}
    {τ σ : Ω → WithTop ℝ≥0} {X M : ℝ≥0 → Ω → ℝ}

variable {r : ℕ → Ω → WithTop ℝ≥0}

def early (A : Set Ω) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) : Set Ω :=
  A ∩ {x | τ x < (T : WithTop ℝ≥0)}

theorem early_meas (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (ht : IsStoppingTime F τ) : MeasurableSet (early A T τ) :=
  F.le T _ ((F.mono time _ ma).inter (ht.measurableSet_lt T))

theorem tail_bound (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (mono : Monotone r) (stop : ∀ n, IsStoppingTime F (r n))
    (start : ∀ n x, (s : WithTop ℝ≥0) ≤ r n x)
    (finish : ∀ᵐ x ∂P, ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ r n x)
    (mart : ∀ n, Martingale (fun t : Icc s T => stoppedProcess X (r n) t.val)
      (interval F s T) P)
    (upper : Martingale (fun t : Icc s T => M t.val) (interval F s T) P)
    (dom : ∀ t ∈ Icc s T, X t ≤ᵐ[P] M t) (n : ℕ) :
    (∫ x in early A T (r n), stoppedProcess X (r n) T x ∂P) ≤
      ∫ x in early A T (r n), M T x ∂P := by
  let b : Icc s T := ⟨T,time,le_rfl⟩
  let V (i : ℕ) := gap A T (r n) (r i)
  have mv : ∀ i, MeasurableSet (V i) := fun i =>
    gap_meas ma (stop n) (stop i) (start n)
  have inc : Monotone V := by
    intro i j le x h
    exact ⟨h.1,h.2.trans_le (min_le_min_left _ (mono le x))⟩
  have eq : early A T (r n) =ᵐ[P] ⋃ i, V i := by
    filter_upwards [finish] with x fx
    change x ∈ early A T (r n) ↔ x ∈ ⋃ i, V i
    constructor
    · rintro ⟨hx,lt⟩
      obtain ⟨i,hi⟩ := fx.exists
      exact mem_iUnion.mpr ⟨i,hx,lt_min lt (lt.trans_le hi)⟩
    · intro mem
      obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      exact ⟨hi.1,hi.2.trans_le (min_le_left ..)⟩
  rw [setIntegral_congr_set eq,setIntegral_congr_set eq]
  apply le_of_tendsto_of_tendsto
    (tendsto_setIntegral_of_monotone mv inc ((mart n).integrable b).integrableOn)
    (tendsto_setIntegral_of_monotone mv inc (upper.integrable b).integrableOn)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact gap_earlier time ma (start n) (stop n) (stop i) (mono hi)
    (mart n) (mart i) upper dom

theorem local_cut_le (time : s ≤ T) (ma : MeasurableSet[F s] A)
    (loc : LocalOn P F s T X)
    (upper : Martingale (fun t : Icc s T => M t.val) (interval F s T) P)
    (dom : ∀ t ∈ Icc s T, X t ≤ᵐ[P] M t) (int : Integrable (X T) P) :
    (∫ x in A, X s x ∂P) ≤ ∫ x in A, X T x ∂P := by
  obtain ⟨r,mono,stop,start,finish,mart⟩ := loc
  let b : Icc s T := ⟨T,time,le_rfl⟩
  let V (n : ℕ) := early A T (r n)
  have mv : ∀ n, MeasurableSet (V n) := fun n => early_meas time ma (stop n)
  have dec : Antitone V := by
    intro i j le x h
    exact ⟨h.1,(mono le x).trans_lt h.2⟩
  have eq : (⋂ n, V n) =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [finish] with x fx
    obtain ⟨n,hn⟩ := fx.exists
    change x ∈ ⋂ n, V n ↔ x ∈ (∅ : Set Ω)
    exact ⟨fun h => (not_lt.mpr hn (mem_iInter.mp h n).2).elim,fun h => h.elim⟩
  have zero (f : Ω → ℝ) (hf : Integrable f P) :
      Tendsto (fun n => ∫ x in V n, f x ∂P) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone mv dec
      (show ∃ i, IntegrableOn f (V i) P from ⟨0,hf.integrableOn⟩)
    rwa [setIntegral_congr_set eq,setIntegral_empty] at h
  have lim := (tendsto_const_nhds (x := ∫ x in A, X T x ∂P)).add
    ((zero (M T) (upper.integrable b)).sub (zero (X T) int))
  rw [sub_self,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards with n
  have sub : V n ⊆ A := fun x hx => hx.1
  have good : (∫ x in A \ V n, stoppedProcess X (r n) T x ∂P) =
      ∫ x in A \ V n, X T x ∂P := by
    apply setIntegral_congr_fun ((F.le _ _ ma).diff (mv n))
    intro x hx
    exact stoppedProcess_eq_of_le (le_of_not_gt fun lt => hx.2 ⟨hx.1,lt⟩)
  rw [setIntegral_sdiff (mv n) ((mart n).integrable b).integrableOn sub,
      setIntegral_sdiff (mv n) int.integrableOn sub,
      ← stopped_cut time ma (start n) (mart n)] at good
  have bad : (∫ x in V n, stoppedProcess X (r n) T x ∂P) ≤ ∫ x in V n, M T x ∂P :=
    tail_bound time ma mono stop start finish mart upper dom n
  change (∫ x in A, X s x ∂P) ≤ (∫ x in A, X T x ∂P) +
    ((∫ x in V n, M T x ∂P) - ∫ x in V n, X T x ∂P)
  linarith

end SHEUnified.PairFive.Stops
