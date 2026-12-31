import SheTheorem.StoppedField

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Classical

variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m}
    {τ : ℕ → Ω → WithTop ℝ≥0} {U : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

/-- Totalize the least-index choice on the complement of the cover. -/
def eligible (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) : Prop :=
  (0 < t ∧ (t : WithTop ℝ≥0) ≤ τ n ω) ∨ ¬ ∃ k, 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ k ω

theorem eligible_exists (τ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ∃ n, eligible τ n t ω := by
  by_cases h : ∃ k, 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ k ω
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def patch (τ : ℕ → Ω → WithTop ℝ≥0) (U : ℕ → ℝ≥0 → Ω → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  let n := Nat.find (eligible_exists τ t ω)
  stopField (τ n) (U n) t ω x

theorem predictable_patch (hτ : ∀ n, IsStoppingTime F (τ n))
    (hu : ∀ n, PredictableField F (U n)) : PredictableField F (patch τ U) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let L (n : ℕ) : Set ((ℝ≥0 × Ω) × ℝ) :=
    {p | 0 < p.1.1 ∧ (p.1.1 : WithTop ℝ≥0) ≤ τ n p.1.2}
  have hl (n : ℕ) : MeasurableSet (L n) :=
    measurable_fst (predictable_stochasticInterval (hτ n))
  let q (n : ℕ) (p : (ℝ≥0 × Ω) × ℝ) := eligible τ n p.1.1 p.1.2
  have hq (n : ℕ) : MeasurableSet {p | q n p} := by
    convert (hl n).union (MeasurableSet.iUnion hl).compl using 1
    ext p
    simp only [q,eligible,L,mem_union,mem_compl_iff,mem_iUnion,mem_ofPred_eq]
  exact Measurable.find (f := fun n (p : (ℝ≥0 × Ω) × ℝ) =>
    stopField (τ n) (U n) p.1.1 p.1.2 p.2) (p := q)
    (fun n => (hu n).stopField (hτ n)) hq (fun p => eligible_exists τ p.1.1 p.1.2)

def timeSpace : Measure (ℝ≥0 × ℝ) :=
  ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).prod volume

theorem skip_time (t : ℝ≥0) : ∀ᵐ p ∂timeSpace, p.1 ≠ t := by
  have ht : ∀ᵐ s ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), s ≠ t := by
    rw [ae_iff,show {s : ℝ≥0 | ¬ s ≠ t} = {t} by ext; simp]
    apply nonpos_iff_eq_zero.mp
    apply (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
    simp
  exact Measure.quasiMeasurePreserving_fst.ae ht

/-- Deterministic testing horizons suffice, with one exceptional event for all caps.
The conclusion includes the right endpoint of the strip. -/
theorem patch_agrees {P : @Measure Ω m} (T : ℝ≥0) (D : Set ℝ)
    (h : ∀ i j, i ≤ j → ∀ r : ℝ≥0, 0 < r → r ≤ T →
      ∀ᵐ ω ∂P, (r : WithTop ℝ≥0) < τ i ω →
        ∀ᵐ p ∂timeSpace, p.1 ∈ Ioc 0 r → p.2 ∈ D → U i p.1 ω p.2 = U j p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂timeSpace, p.1 ∈ Ioc 0 T → p.2 ∈ D →
      ∀ j, (p.1 : WithTop ℝ≥0) ≤ τ j ω → patch τ U p.1 ω p.2 = U j p.1 ω p.2 := by
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have all (i j k : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ p ∂timeSpace,
      i ≤ j → 0 < q k → q k ≤ T → (q k : WithTop ℝ≥0) < τ i ω →
      p.1 ∈ Ioc 0 (q k) → p.2 ∈ D → U i p.1 ω p.2 = U j p.1 ω p.2 := by
    by_cases hc : i ≤ j ∧ 0 < q k ∧ q k ≤ T
    · filter_upwards [h i j hc.1 (q k) hc.2.1 hc.2.2] with ω hw
      by_cases ht : (q k : WithTop ℝ≥0) < τ i ω
      · filter_upwards [hw ht] with p hp using fun _ _ _ _ => hp
      exact Eventually.of_forall fun _ _ _ _ ht' => (ht ht').elim
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ a b c => (hc ⟨a,b,c⟩).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (all i j)]
    with ω hw
  have cut (i : ℕ) : ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = min (τ i ω) (T : WithTop ℝ≥0) :=
    WithTop.ne_top_iff_exists.mp ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T)).ne
  choose t ht using cut
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hw i j),
    ae_all_iff.mpr fun i => skip_time (t i)] with p hp hn
  intro hT hD j hj
  let i := Nat.find (eligible_exists τ p.1 ω)
  have hij : i ≤ j := Nat.find_min' (eligible_exists τ p.1 ω) (Or.inl ⟨hT.1,hj⟩)
  have hi : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ i ω :=
    (Nat.find_spec (eligible_exists τ p.1 ω)).resolve_right fun H => H ⟨j,hT.1,hj⟩
  have hlt : p.1 < t i := lt_of_le_of_ne (WithTop.coe_le_coe.mp
    ((ht i).symm ▸ le_min hi.2 (WithTop.coe_le_coe.mpr hT.2))) (hn i)
  obtain ⟨_,⟨k,rfl⟩,hk,hk'⟩ := hd.exists_between hlt
  have hr := WithTop.coe_lt_coe.mpr hk'
  rw [ht i,lt_min_iff] at hr
  change stopField (τ i) (U i) p.1 ω p.2 = _
  rw [stopField,if_pos hi]
  exact hp i j k hij (hT.1.trans hk) (WithTop.coe_lt_coe.mp hr.2).le hr.1 ⟨hT.1,hk.le⟩ hD

end Unified.Theory10
#print axioms Unified.Theory10.predictable_patch
#print axioms Unified.Theory10.patch_agrees
