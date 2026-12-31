import Unified.Theory11.Above
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


def arrivals (P : Model D) (N : MarkedPRM α μ F) (M : ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :=
  aboveRead P M (N.N ω) (τ ω) (τ ω+T)

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (H : Observations N) (P : Model D) (hM : 0 < M) (T : ℝ≥0)

include hτ H hM in
theorem seen_prefix [F.IsComplete μ] (t : ℝ≥0) (n : ℕ) :
    Measurable[F t] (fun ω => token (prefixAt (arrivals P N M τ T ω) t) n) := by
  obtain ⟨W,hw,he⟩ := observed_cells hτ H P hM T t
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) (hw n hB)
  filter_upwards [above_exists hτ H P hM T,he] with ω ha hh
  simp only [mem_preimage,arrivals,prefix_match (above_read ha) hh.1 hh.2.1]

def arrival (P : Model D) (N : MarkedPRM α μ F) (M : ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) := token (arrivals P N M τ T ω) n

def stopAt (P : Model D) (N : MarkedPRM α μ F) (M : ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) := edge (τ ω) (τ ω+T) (arrivals P N M τ T ω) n

lemma stopAt_bounds (N : MarkedPRM α μ F) (M : ℝ) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    stopAt P N M τ T n ω ≤ stopAt P N M τ T (n+1) ω ∧ stopAt P N M τ T (n+1) ω ≤ τ ω + T ∧
    (stopAt P N M τ T n ω = stopAt P N M τ T (n+1) ω → arrival P N M τ T n ω = 0) := by
  obtain ⟨ho,hb⟩ := above_valid P M (N.N ω) (τ ω) (τ ω+T)
  exact edge_bounds le_self_add ho hb n

include hτ H hM in
theorem arrival_stop [F.IsComplete μ] (n : ℕ) :
    IsStoppingTime F (fun ω => (stopAt P N M τ T (n+1) ω : WithTop ℝ≥0)) := by
  intro t
  have hv := seen_prefix hτ H P hM T t n
  have hs := Unified.Shift.stopping hτ T t
  convert hs.union (hv (measurableSet_singleton 0).compl) using 1
  ext ω
  simp only [mem_ofPred_eq,WithTop.coe_le_coe,mem_union,mem_preimage,mem_compl_iff,mem_singleton_iff]
  have ho := (above_valid P M (N.N ω) (τ ω) (τ ω+T)).1
  have hb := (stopAt_bounds P T N M τ n ω).2.1
  change (arrivals P N M τ T ω).Pairwise (fun p q => p.1 < q.1) at ho
  rw [token_prefix ho]
  change markEnd (τ ω + T) (arrival P N M τ T n ω) ≤ t ↔
    _ ∨ (if (arrival P N M τ T n ω).1 ≤ t then arrival P N M τ T n ω else 0) ≠ 0
  change markEnd (τ ω + T) (arrival P N M τ T n ω) ≤ τ ω + T at hb
  unfold markEnd at *
  split_ifs at * <;> grind

include hτ H hM in
theorem arrival_seen [F.IsComplete μ] (n : ℕ) :
    Measurable[(arrival_stop hτ H P hM T n).measurableSpace] (arrival P N M τ T n) := by
  intro B hB
  let E := arrival P N M τ T n ⁻¹' B
  let r := stopAt P N M τ T (n+1)
  have hr := arrival_stop hτ H P hM T n
  have hm (t) : MeasurableSet[F t] (E ∩ {ω | (r ω : WithTop ℝ≥0) ≤ ↑t}) := by
    convert ((seen_prefix hτ H P hM T t n) hB).inter (hr t) using 1
    ext ω
    have ho := (above_valid P M (N.N ω) (τ ω) (τ ω+T)).1
    change (arrivals P N M τ T ω).Pairwise (fun p q => p.1 < q.1) at ho
    simp only [E,mem_preimage,mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe,token_prefix ho]
    change arrival P N M τ T n ω ∈ B ∧ r ω ≤ t ↔
      (if (arrival P N M τ T n ω).1 ≤ t then arrival P N M τ T n ω else 0) ∈ B ∧ r ω ≤ t
    change _ ∧ markEnd (τ ω + T) (arrival P N M τ T n ω) ≤ t ↔
      _ ∧ markEnd (τ ω + T) (arrival P N M τ T n ω) ≤ t
    unfold markEnd
    split_ifs <;> grind
  refine (hr.measurableSet E).mpr ⟨?_,hm⟩
  have he : E = ⋃ k : ℕ, E ∩ {ω | (r ω : WithTop ℝ≥0) ≤ ↑(k:ℝ≥0)} := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe]
    exact ⟨fun h => (exists_nat_ge (r ω)).imp fun _ hk => ⟨h,hk⟩,fun ⟨_,h,_⟩ => h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => (le_iSup (fun t => F t) (k:ℝ≥0)) _ (hm k)

def actualSchedule [F.IsComplete μ] (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (H : Observations N) (P : Model D) (hM : 0 < M) (T : ℝ≥0) : Schedule P N M τ T where
  time := stopAt P N M τ T
  point := arrival P N M τ T
  initial := rfl
  first := hτ
  step n := by
    refine ⟨arrival_stop hτ H P hM T n,fun ω => (stopAt_bounds P T N M τ n ω).1,
      arrival_seen hτ H P hM T n,?_⟩
    filter_upwards [above_exists hτ H P hM T] with ω h using one_at (above_read h) n
  bound n ω := by
    cases n with
    | zero => exact (show τ ω ≤ τ ω + T from le_self_add)
    | succ n => exact (stopAt_bounds P T N M τ n ω).2.1
  done ω := by
    refine ⟨(arrivals P N M τ T ω).length + 1,?_⟩
    simp [stopAt,edge,token,markEnd]
  idle n ω := (stopAt_bounds P T N M τ n ω).2.2

include hτ H in
theorem full_pair [F.IsComplete μ] [F.IsRightContinuous] (ha : Measurable[hτ.measurableSpace] a)
    (hb : Measurable[hτ.measurableSpace] b) :
    ∃ X Y, FullAfter P N τ T a X ∧ FullAfter P N τ T b Y ∧
      ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
        X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  let S := actualSchedule hτ H P (show (0:ℝ) < 1 from one_pos) T
  obtain ⟨U⟩ := stages_exist S one_pos ha
  obtain ⟨V⟩ := stages_exist S one_pos hb
  exact ⟨joined U,joined V,joined_equation U one_pos,joined_equation V one_pos,
    joined_order U V one_pos⟩

end Unified.Theory11
