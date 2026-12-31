import Unified.Theory07.ConditionalLoss

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u C : ℝ} {π₀ : Measure ℝ}

/-- The literal half-open time intervals in the frozen statement. -/
def halfFailure (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (J : ℕ) (u K q : ℝ) :=
  ⋃ i ∈ Finset.Icc 1 J, hits (pathAbs X W)
    {t | v J i ≤ (t : ℝ) ∧ (t : ℝ) ≤ u ∧ (t : ℝ) < v J (i-1)} (radius K q i)

omit [MeasurableSpace Ω] in
theorem half_subset (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (J : ℕ) (u K q : ℝ) :
    halfFailure X W J u K q ⊆ failure X W J u K q := by
  intro ω hw
  obtain ⟨i,hi,t,⟨hl,hu,ht⟩,he⟩ := mem_iUnion₂.mp hw
  exact mem_iUnion₂.mpr ⟨i,hi,t,⟨hl,hu,Or.inl ht⟩,he⟩

omit [MeasurableSpace Ω] in
theorem before_end (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (hu : u < 1 - s J) (K q : ℝ) :
    failure X W J u K q = halfFailure X W J u K q := by
  apply Subset.antisymm _ (half_subset X W J u K q)
  intro ω hw
  obtain ⟨i,hi,t,⟨hl,ht,hr⟩,he⟩ := mem_iUnion₂.mp hw
  refine mem_iUnion₂.mpr ⟨i,hi,t,⟨hl,ht,hr.resolve_right ?_⟩,he⟩
  rintro ⟨_,heq⟩
  exact hu.not_ge (by simpa [heq,v,s] using ht)

omit [MeasurableSpace Ω] in
theorem half_union (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (J : ℕ) (u K q : ℝ) :
    halfFailure X W J u K q =
      ⋃ n, failure X W J (min u (below (1-s J) n)) K q := by
  have hlt (n : ℕ) : min u (below (1-s J) n) < 1-s J :=
    (min_le_right _ _).trans_lt (below_lt _ _)
  simp_rw [fun n => before_end X W (hlt n) K q]
  ext ω
  rw [mem_iUnion]
  constructor
  · intro hw
    obtain ⟨i,hi,t,⟨hl,ht,hr⟩,he⟩ := mem_iUnion₂.mp hw
    have hs : v J (i-1) ≤ 1-s J := by
      have ha := s_anti (Nat.zero_le (i-1))
      simpa [v,s] using sub_le_sub ha (le_refl (s J))
    obtain ⟨n,hn⟩ := ((below_limit _).eventually (lt_mem_nhds (hr.trans_le hs))).exists
    exact ⟨n,mem_iUnion₂.mpr ⟨i,hi,t,⟨hl,le_min ht (le_of_lt hn),hr⟩,he⟩⟩
  · rintro ⟨n,hw⟩
    obtain ⟨i,hi,t,⟨hl,ht,hr⟩,he⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨i,hi,t,⟨hl,ht.trans (min_le_left _ _),hr⟩,he⟩

omit [IsProbabilityMeasure P] in
theorem half_nullMeas (h : IsBrownianReal W P) (hx : AEMeasurable X P)
    (J : ℕ) (u K q : ℝ) : NullMeasurableSet (halfFailure X W J u K q) P := by
  rw [half_union]
  exact .iUnion (fun n => failure_nullMeas h hx J _ K q)

theorem frozen_loss (h : IsBrownianReal W P) (hx : HasLaw X π₀ P)
    (hi : Integrable (fun x => x^4) π₀) (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2)
    (hK : 0 < K) (hq : 2 < q) (hu : u ≤ 1 - s J) :
    NullMeasurableSet (halfFailure X W J u K q) P ∧
    P.real (halfFailure X W J u K q) ≤ lossBound J K q C ∧
    TendstoUniformly (fun k j => lossBound j k q C) (fun _ => 0) atTop := by
  obtain ⟨_,hb,_,hl⟩ := brownian_killing_loss h hx hi hm hK hq hu
  exact ⟨half_nullMeas h hx.aemeasurable J u K q,
    (measureReal_mono (half_subset X W J u K q)).trans hb,hl⟩

omit [IsProbabilityMeasure P] in
theorem survival_before_end (hJ : 3 ≤ J) (hu : u ≤ 3/4) (x K q : ℝ) :
    survival W P J u K q x = P.real (halfFailure (fun _ => x) W J u K q)ᶜ := by
  have hs : s J ≤ 1/8 := (s_anti hJ).trans (by norm_num [s])
  unfold survival
  rw [before_end _ _ (by linarith : u < 1-s J)]

#print axioms half_subset
#print axioms before_end
#print axioms half_union
#print axioms half_nullMeas
#print axioms frozen_loss
#print axioms survival_before_end
end Unified.Theory07.Killing
