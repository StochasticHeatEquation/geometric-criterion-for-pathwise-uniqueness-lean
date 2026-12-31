import Unified.Theory14.StrictFirst

/-! The countable selection and terminal-event step in the candidate
strict zoom argument. Compare CriticalGeometry.hitByVisits in BoundaryRoute. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {F : Filtration ℕ m}

/-- No measurability of the exceptional set in the past is needed. -/
def PastVersion (P : Measure Ω) (F : Filtration ℕ m) (B : Set Ω) : Prop :=
  ∃ C : Set Ω, MeasurableSet[⨆ n, F n] C ∧ B =ᵐ[P] C

def flag (B : Set Ω) : Ω → ℝ := B.indicator fun _ => 1

theorem past_of_measurable {B : Set Ω} (h : MeasurableSet[⨆ n, F n] B) :
    PastVersion P F B := ⟨B,h,Eventually.of_forall fun _ => Iff.rfl⟩

variable [IsProbabilityMeasure P]

theorem PastVersion.convergence {B : Set Ω} (h : PastVersion P F B) :
    ∀ᵐ ω ∂P, Tendsto (fun i => P[flag B | F i] ω) atTop (𝓝 (flag B ω)) := by
  obtain ⟨C,hC,e⟩ := h
  have le : (⨆ i, F i) ≤ m := iSup_le F.le
  have hi : Integrable (flag C) P := (integrable_const _).indicator (le _ hC)
  have hm : StronglyMeasurable[⨆ i, F i] (flag C) :=
    stronglyMeasurable_const.indicator hC
  have he : flag C =ᵐ[P] flag B := by
    filter_upwards [e] with ω hw
    by_cases hω : ω ∈ B
    · rw [flag,flag,indicator_of_mem hω,indicator_of_mem (hw.mp hω)]
    · rw [flag,flag,indicator_of_notMem hω,indicator_of_notMem (mt hw.mpr hω)]
  have hcond (i : ℕ) : P[flag C | F i] =ᵐ[P] P[flag B | F i] := condExp_congr_ae he
  filter_upwards [hi.tendsto_ae_condExp (ℱ := F) hm,he,ae_all_iff.mpr hcond] with ω ht hw hc
  rw [← hw]
  exact ht.congr hc

variable {A : ℕ → ℕ → Set Ω} {B : ℕ → Set Ω} {c : ℕ → ℝ}

omit [IsProbabilityMeasure P] in
theorem selected_bound (ha : ∀ i k, MeasurableSet[F i] (A i k))
    (lower : ∀ i k j, ∀ᵐ ω ∂P.restrict (A i k), c j ≤ P[flag (B j) | F i] ω) :
    ∀ᵐ ω ∂P, ∀ i k, first (A i) ω = some k → ∀ j, c j ≤ P[flag (B j) | F i] ω := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  have h (j : ℕ) := (ae_restrict_iff' (F.le i _ (ha i k))).mp (lower i k j)
  filter_upwards [ae_all_iff.mpr h] with ω hw hs j
  exact hw j (first_some.mp hs).1

/-- Each event can have its own strictly positive lower bound. No
independence between levels or between candidates is used. -/
theorem conditional_hits (ha : ∀ i k, MeasurableSet[F i] (A i k))
    (hb : ∀ j, PastVersion P F (B j)) (hc : ∀ j, 0 < c j)
    (lower : ∀ i k j, ∀ᵐ ω ∂P.restrict (A i k), c j ≤ P[flag (B j) | F i] ω) :
    ∀ᵐ ω ∂P, (∃ᶠ i in atTop, ∃ k, ω ∈ A i k) → ∀ j, ω ∈ B j := by
  filter_upwards [selected_bound ha lower,ae_all_iff.mpr (fun j => (hb j).convergence)]
    with ω hs ht hv j
  have hfreq : ∃ᶠ i in atTop, c j ≤ P[flag (B j) | F i] ω := by
    apply hv.mono
    intro i h
    obtain ⟨k,hk⟩ := first_exists.mpr h
    exact hs i k hk j
  have hpos := ge_of_tendsto_of_frequently (ht j) hfreq
  by_contra h
  exact (hc j).not_ge (by simpa [flag,indicator_of_notMem h] using hpos)

theorem conditional_hits_of_infinite (ha : ∀ i k, MeasurableSet[F i] (A i k))
    (hb : ∀ j, PastVersion P F (B j)) (hc : ∀ j, 0 < c j)
    (lower : ∀ i k j, ∀ᵐ ω ∂P, ω ∈ A i k → c j ≤ P[flag (B j) | F i] ω) :
    ∀ᵐ ω ∂P, Set.Infinite {i | ∃ k, ω ∈ A i k} → ∀ j, ω ∈ B j := by
  have h := conditional_hits ha hb hc (fun i k j =>
    (ae_restrict_iff' (F.le i _ (ha i k))).mpr (lower i k j))
  filter_upwards [h] with ω hw hi
  exact hw (Nat.frequently_atTop_iff_infinite.mpr hi)

end Unified.Theory14.StrictVisits
