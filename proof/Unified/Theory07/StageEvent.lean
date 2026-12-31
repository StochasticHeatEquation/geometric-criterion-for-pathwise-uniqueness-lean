import Unified.Theory07.ContinuousMax

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u : ℝ}

def s (i : ℕ) : ℝ := (1/2 : ℝ)^i
def v (J i : ℕ) := s i - s J
def horizon (i : ℕ) : ℝ≥0 := ⟨2*s i,by unfold s; positivity⟩
def radius (K q : ℝ) (i : ℕ) := K * s i ^ (1/q)

theorem s_pos (i : ℕ) : 0 < s i := by unfold s; positivity

theorem s_anti : Antitone s :=
  fun _ _ hij => pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

theorem s_prev (hi : 1 ≤ i) : s (i-1) = 2*s i := by
  cases i with
  | zero => omega
  | succ n => simp only [s,Nat.succ_sub_one,pow_succ]; ring

theorem radius_pos (hK : 0 < K) (q : ℝ) (i : ℕ) : 0 < radius K q i :=
  mul_pos hK (rpow_pos_of_pos (s_pos i) _)

theorem radius_anti (hK : 0 < K) (hq : 2 < q) : Antitone (radius K q) := by
  intro i j hij
  have hq' : 0 < q := by linarith
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (s_pos _).le (s_anti hij) (by positivity)) hK.le

/-- Right endpoints move to the next stage, except for the final time. -/
def stage (J i : ℕ) (u : ℝ) : Set ℝ≥0 :=
  {t | v J i ≤ (t : ℝ) ∧ (t : ℝ) ≤ u ∧
    ((t : ℝ) < v J (i-1) ∨ (i = 1 ∧ (t : ℝ) = v J 0))}

theorem stage_empty (hu : u < v J i) : stage J i u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ ht => hu.not_ge (ht.1.trans ht.2.1)

theorem stage_end {t : ℝ≥0}
    (ht : (t : ℝ) = v J (i-1)) : t ∈ stage J i u ↔ i = 1 ∧ 1 - s J ≤ u := by
  constructor
  · rintro ⟨_,hu,h | ⟨rfl,he⟩⟩
    · exact (ht.not_lt h).elim
    · exact ⟨rfl,by simpa [he,v,s] using hu⟩
  · rintro ⟨rfl,hu⟩
    have he : (t : ℝ) = v J 0 := ht
    exact ⟨by rw [he]; unfold v; exact sub_le_sub (s_anti (Nat.zero_le 1)) le_rfl,
      by simpa [he,v,s] using hu,Or.inr ⟨rfl,he⟩⟩

theorem stage_time (hi : 1 ≤ i) (ht : t ∈ stage J i u) : t ∈ Iic (horizon i) := by
  have hu : (t : ℝ) ≤ v J (i-1) := by
    rcases ht.2.2 with h | ⟨rfl,he⟩
    · exact h.le
    · exact he.le
  unfold v at hu
  rw [s_prev hi] at hu
  change (t : ℝ) ≤ 2*s i
  exact hu.trans (sub_le_self _ (s_pos J).le)

def truncStage (J i : ℕ) (u : ℝ) (n : ℕ) : Set ℝ≥0 :=
  {t | v J i ≤ (t : ℝ) ∧ (t : ℝ) ≤ u ∧
    (t : ℝ) ≤ if i = 1 then v J 0 else below (v J (i-1)) n}

theorem trunc_compact (J i : ℕ) (u : ℝ) (n : ℕ) : IsCompact (truncStage J i u n) := by
  apply (compact_times u.toNNReal).of_isClosed_subset
  · exact (isClosed_le continuous_const NNReal.continuous_coe).inter
      ((isClosed_le NNReal.continuous_coe continuous_const).inter
        (isClosed_le NNReal.continuous_coe continuous_const))
  · intro t ht
    change (t : ℝ) ≤ (u.toNNReal : ℝ)
    exact ht.2.1.trans (Real.le_coe_toNNReal u)

theorem stage_union (J i : ℕ) (u : ℝ) :
    stage J i u = ⋃ n, truncStage J i u n := by
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨hl,hu,h⟩
    by_cases he : i = 1
    · subst i
      refine ⟨0,hl,hu,?_⟩
      rw [ite_eq_left rfl]
      exact h.elim (fun e => e.le) (fun e => e.2.le)
    · have hlt := h.resolve_right (fun e => he e.1)
      obtain ⟨n,hn⟩ := ((below_limit _).eventually (lt_mem_nhds hlt)).exists
      exact ⟨n,hl,hu,by rw [ite_eq_right he]; exact le_of_lt hn⟩
  · rintro ⟨n,hl,hu,h⟩
    refine ⟨hl,hu,?_⟩
    split at h
    · subst i
      exact h.lt_or_eq.imp_right (fun he => ⟨rfl,he⟩)
    · exact Or.inl (h.trans_lt (below_lt _ _))

def pathAbs (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) := fun t ω => |X ω + W t ω|

def failure (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (J : ℕ) (u K q : ℝ) :=
  ⋃ i ∈ Finset.Icc 1 J, hits (pathAbs X W) (stage J i u) (radius K q i)

omit [MeasurableSpace Ω] in
theorem failure_zero (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (u K q : ℝ) :
    failure X W 0 u K q = ∅ := by simp [failure]

omit [IsProbabilityMeasure P] in
theorem failure_nullMeas (h : IsBrownianReal W P) (hx : AEMeasurable X P)
    (J : ℕ) (u K q : ℝ) : NullMeasurableSet (failure X W J u K q) P := by
  unfold failure
  refine NullMeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 J)) ?_
  intro i _
  have he : hits (pathAbs X W) (stage J i u) (radius K q i) =
      ⋃ n, hits (pathAbs X W) (truncStage J i u n) (radius K q i) := by
    ext ω
    simp only [stage_union,hits,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨t,⟨n,ht⟩,he⟩ => ⟨n,t,ht,he⟩,fun ⟨n,t,ht,he⟩ => ⟨t,⟨n,ht⟩,he⟩⟩
  rw [he]
  apply NullMeasurableSet.iUnion
  intro n
  exact hits_nullMeas (W := pathAbs X W)
    (fun t => continuous_abs.measurable.comp_aemeasurable (hx.add (h.aemeasurable t)))
    (h.cont.mono fun _ hc => (continuous_const.add hc).abs) (trunc_compact J i u n) _

def initialBad (X : Ω → ℝ) (J : ℕ) (K q : ℝ) := {ω | radius K q J / 2 < |X ω|}

omit [MeasurableSpace Ω] in
theorem failure_subset (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (J : ℕ) (u : ℝ)
    (hK : 0 < K) (hq : 2 < q) :
    failure X W J u K q ⊆ initialBad X J K q ∪
      ⋃ i ∈ Finset.Icc 1 J, hits (absW W) (Iic (horizon i)) (radius K q i / 2) := by
  intro ω hw
  by_cases hb : ω ∈ initialBad X J K q
  · exact Or.inl hb
  obtain ⟨i,hi,t,ht,he⟩ := mem_iUnion₂.mp hw
  obtain ⟨hi',hiJ⟩ := Finset.mem_Icc.mp hi
  refine Or.inr (mem_iUnion₂.mpr ⟨i,hi,t,stage_time hi' ht,?_⟩)
  have hx : |X ω| ≤ radius K q J / 2 := le_of_not_gt hb
  change radius K q i ≤ |X ω + W t ω| at he
  change radius K q i / 2 ≤ |W t ω|
  linarith only [hx,radius_anti hK hq hiJ,he,abs_add_le (X ω) (W t ω)]

omit [IsProbabilityMeasure P] in
theorem failure_sup_subset (h : IsBrownianReal W P) (X : Ω → ℝ) (J : ℕ) (u : ℝ)
    (hK : 0 < K) (hq : 2 < q) :
    failure X W J u K q ≤ᵐ[P] initialBad X J K q ∪
      ⋃ i ∈ Finset.Icc 1 J, supEvent W (horizon i) (radius K q i / 2) := by
  have hall := ae_all_iff.mpr (fun i => (supEvent_ae h (horizon i) (radius K q i / 2)).symm)
  filter_upwards [hall] with ω hw
  intro he
  rcases failure_subset X W J u hK hq he with hb|hb
  · exact Or.inl hb
  obtain ⟨i,hi,he'⟩ := mem_iUnion₂.mp hb
  exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,(hw i).mp he'⟩)

omit [IsProbabilityMeasure P] in
theorem failure_measurable [P.IsComplete] (h : IsBrownianReal W P) (hx : AEMeasurable X P)
    (J : ℕ) (u K q : ℝ) : MeasurableSet (failure X W J u K q) :=
  (failure_nullMeas h hx J u K q).measurable_of_complete

theorem stage_cover (hJ : 1 ≤ J) (hu : u ≤ 1 - s J) :
    (⋃ i ∈ Finset.Icc 1 J, stage J i u) = {t : ℝ≥0 | (t : ℝ) ≤ u} := by
  ext t
  rw [mem_iUnion₂]
  constructor
  · exact fun ⟨_,_,ht⟩ => ht.2.1
  intro ht
  change (t : ℝ) ≤ u at ht
  let L := (Finset.Icc 1 J).filter fun i => v J i ≤ (t : ℝ)
  have hL : L.Nonempty := ⟨J,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hJ,le_rfl⟩,by simp [v]⟩⟩
  let i := L.min' hL
  have hi : i ∈ L := L.min'_mem hL
  have hd := Finset.mem_filter.mp hi
  refine ⟨i,hd.1,hd.2,ht,?_⟩
  by_cases he : i = 1
  · have hle : (t : ℝ) ≤ v J 0 := by simpa [v,s] using ht.trans hu
    rw [he]
    exact hle.lt_or_eq.imp_right (fun e => ⟨rfl,e⟩)
  left
  by_contra! hh
  have h1 := Finset.mem_Icc.mp hd.1
  have hm : i - 1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hh⟩
  have hl : i ≤ i-1 := L.min'_le _ hm
  omega

omit [MeasurableSpace Ω] in
theorem stay_iff {ω : Ω} :
    ω ∉ failure X W J u K q ↔
      ∀ i ∈ Finset.Icc 1 J, ∀ t ∈ stage J i u, |X ω + W t ω| < radius K q i := by
  simp [failure,hits,pathAbs]

omit [IsProbabilityMeasure P] in
theorem initialBad_nullMeas (hx : AEMeasurable X P) (J : ℕ) (K q : ℝ) :
    NullMeasurableSet (initialBad X J K q) P :=
  nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hx)

theorem stage_unique {j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : t ∈ stage J i u) (ht' : t ∈ stage J j u) : i = j := by
  have hlt (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n)
      (h : t ∈ stage J m u) (h' : t ∈ stage J n u) : False := by
    have hl := h'.2.2.resolve_right (fun he => by omega)
    have hl' : v J (n-1) ≤ v J m := sub_le_sub (s_anti (by omega)) le_rfl
    exact (not_lt_of_ge (hl'.trans h.1)) hl
  exact le_antisymm (le_of_not_gt (fun e => hlt j i hj e ht' ht))
    (le_of_not_gt (fun e => hlt i j hi e ht ht'))

#print axioms s_pos
#print axioms s_anti
#print axioms s_prev
#print axioms radius_pos
#print axioms radius_anti
#print axioms stage_empty
#print axioms stage_end
#print axioms stage_time
#print axioms trunc_compact
#print axioms stage_union
#print axioms failure_zero
#print axioms failure_nullMeas
#print axioms failure_subset
#print axioms failure_sup_subset
#print axioms failure_measurable
#print axioms stage_cover
#print axioms stay_iff
#print axioms initialBad_nullMeas
#print axioms stage_unique
end Unified.Theory07.Killing
