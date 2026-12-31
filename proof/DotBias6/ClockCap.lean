import Unified.BridgeBudget
import Mathlib.MeasureTheory.Measure.Continuity

/-! A predictable cap even on paths with infinite uncut clock.
An increasing clock is read at strictly earlier dense times. At most
one time slice is left uncovered, and that slice has zero mass. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {S Ω : Type*} [MeasurableSpace S] [m : MeasurableSpace Ω]
  {F : Filtration ℝ≥0 m} {ρ : Measure S} {time : S → ℝ≥0} {K : ℝ≥0∞}

theorem dense_cap (h0 : ∀ t, ρ {s | time s = t} = 0) (U : Set S)
    (hh : ∀ s ∈ U, ∀ i : ℕ, denseSeq ℝ≥0 i < time s →
      ρ {y | time y ≤ denseSeq ℝ≥0 i} ≤ K) : ρ U ≤ K := by
  let q := denseSeq ℝ≥0
  let J := {i : ℕ // ρ {y | time y ≤ q i} ≤ K}
  let V := fun i : J => {y | time y ≤ q i.val}
  have hd : Directed (· ⊆ ·) V := by
    intro i j
    rcases le_total (q i.val) (q j.val) with e|e
    · exact ⟨j,fun _ h => le_trans h e,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,fun _ h => le_trans h e⟩
  let G := ⋃ i, V i
  have hg : ρ G ≤ K := by
    rw [show G = ⋃ i, V i from rfl,hd.measure_iUnion]
    exact iSup_le fun i => i.property
  have ht {x y : S} (hx : x ∉ G) (hy : y ∈ U) : time y ≤ time x := by
    by_contra! h
    obtain ⟨_,⟨i,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between h
    exact hx (mem_iUnion.mpr ⟨⟨i,hh y hy i hu⟩,hl.le⟩)
  by_cases h : U ⊆ G
  · exact (measure_mono h).trans hg
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  have hu : U ⊆ G ∪ {y | time y = time x} := by
    intro y hy
    by_cases he : y ∈ G
    · exact Or.inl he
    · exact Or.inr ((ht hx' hy).antisymm (ht he hx))
  exact (measure_mono hu).trans ((measure_union_le _ _).trans (by rw [h0,add_zero]; exact hg))

def clockOpen (C : ℝ≥0 → Ω → ℝ≥0∞) (K : ℝ≥0∞) : Set (ℝ≥0 × Ω) :=
  {p | ∀ i : ℕ, denseSeq ℝ≥0 i < p.1 → C (denseSeq ℝ≥0 i) p.2 ≤ K}

theorem clockOpen_pred {C : ℝ≥0 → Ω → ℝ≥0∞} (hc : ∀ t, Measurable[F t] (C t))
    (K : ℝ≥0∞) : MeasurableSet[F.predictable] (clockOpen C K) := by
  let q := denseSeq ℝ≥0
  have h (i : ℕ) : MeasurableSet[F.predictable] (Ioi (q i) ×ˢ {ω | K < C (q i) ω}) :=
    measurableSet_predictable_Ioi_prod
      (measurableSet_lt measurable_const (hc _))
  have e : clockOpen C K = (⋃ i : ℕ, Ioi (q i) ×ˢ {ω | K < C (q i) ω})ᶜ := by
    ext p
    simp [clockOpen,q]
  rw [e]
  exact (MeasurableSet.iUnion h).compl

theorem cap_predictable {ρ : Ω → Measure S}
    (h0 : ∀ ω t, ρ ω {s | time s = t} = 0)
    (hc : ∀ t, Measurable[F t] (fun ω => ρ ω {s | time s ≤ t})) (K : ℝ≥0∞) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | ρ p.2 {s | time s ≤ p.1} ≤ K} := by
  let C := fun t ω => ρ ω {s | time s ≤ t}
  have he : {p : ℝ≥0 × Ω | C p.1 p.2 ≤ K} = clockOpen C K := by
    ext p
    constructor
    · intro hp i hi
      exact (measure_mono (fun s hs => le_trans hs hi.le)).trans
        (show ρ p.2 {s | time s ≤ p.1} ≤ K from hp)
    · intro hp
      exact dense_cap (h0 p.2) _ (fun _ hs i hi => hp i (hi.trans_le hs))
  change MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | C p.1 p.2 ≤ K}
  rw [he]
  exact clockOpen_pred (C := C) hc K

theorem cap_mass (h0 : ∀ t, ρ {s | time s = t} = 0) (K : ℝ≥0∞) :
    ρ {s | ρ {y | time y ≤ time s} ≤ K} ≤ K := by
  refine dense_cap h0 _ ?_
  intro s hs i hi
  exact (measure_mono (fun y hy => le_trans hy hi.le)).trans hs

theorem cap_unchanged (h : ρ univ ≤ K) (s : S) :
    ρ {y | time y ≤ time s} ≤ K :=
  (measure_mono (subset_univ _)).trans h

variable {ν : Measure S} {W : S → ℝ≥0∞}

/-- Arbitrary nonnegative measurable clock density. No preliminary
integrability over the original probability space is required. -/
theorem capped_integral (ht : Measurable time) (h0 : ∀ t, ν {s | time s = t} = 0)
    (W : S → ℝ≥0∞) (K : ℝ≥0∞) :
    let C := fun t => ∫⁻ s in {y | time y ≤ t}, W s ∂ν
    ∫⁻ s in {y | C (time y) ≤ K}, W s ∂ν ≤ K := by
  intro C
  let θ := ν.withDensity W
  have hθ (t) : θ {s | time s = t} = 0 :=
    withDensity_absolutelyContinuous _ _ (h0 t)
  have eq (t) : θ {s | time s ≤ t} = C t :=
    withDensity_apply _ (measurableSet_le ht measurable_const)
  have hm : Monotone C := fun _ _ h =>
    lintegral_mono_set (fun _ hy => le_trans hy h)
  have hm' : MeasurableSet {y | C (time y) ≤ K} :=
    measurableSet_le (hm.measurable.comp ht) measurable_const
  have h := cap_mass hθ K
  simp_rw [eq] at h
  exact (withDensity_apply W hm').symm.trans_le h

#check @cap_predictable
#check @capped_integral
#print axioms dense_cap
#print axioms cap_predictable
#print axioms cap_mass
#print axioms capped_integral
end DotBias6
