import Unified.RenewCompact
import Unified.ClockStop

/-! Conditional compact containment at deterministic times transfers to the
entire family of upper grid approximations of a finite stopping time. -/
open scoped Function
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {ξ : Ω → FiniteMeasure ℝ}

def BadProfile (X : Paths.Process Ω) (s t : ℝ≥0) (K : Set C(ℝ,ℝ≥0)) : Set Ω :=
  {ω | ¬ ∃ v ∈ K, (X (s+t) ω : Measure ℝ) = densityMeasure v}

def ConditionalCompact (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (t : ℝ≥0) : Prop :=
  ∀ (L : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ K : Set C(ℝ,ℝ≥0), IsCompact K ∧
    ∀ (s : ℝ≥0) (B : Set Ω), MeasurableSet[F s] B →
      (∀ ω ∈ B, (X s ω).mass ≤ (L:ℝ≥0)) → P (B ∩ BadProfile X s t K) ≤ ε * P B

/-- One mass threshold works simultaneously for all the grids, since they
sample each path only up to time τ + 1. -/
theorem RandomPaths.grid_mass [IsFiniteMeasure P] [F.IsComplete P]
    (h : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : ℕ, P {ω | ∃ n, (L:ℝ) < (X (up τ n ω) ω).mass} ≤ ε := by
  let A (L : ℕ) := {ω | ∃ n, (L:ℝ) < (X (up τ n ω) ω).mass}
  have hm : Antitone A := by
    intro i j hij ω hw
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,lt_of_le_of_lt (Nat.cast_le.mpr hij) hn⟩
  have hs (L : ℕ) : MeasurableSet (A L) := by
    unfold A
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun n => ?_
    have hx := read_stopping (up_stop hτ n) h.adapted h.cadlag
    exact measurableSet_lt measurable_const (Clock.measurable_mass.comp
      (hx.mono (up_stop hτ n).measurableSpace_le le_rfl))
  have he : P (⋂ L, A L) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.cadlag] with ω hw
    obtain ⟨L,hL⟩ := Clock.below_some_level hw (τ ω + 1)
    intro ha
    obtain ⟨n,hn⟩ := mem_iInter.mp ha L
    have hu : up τ n ω ≤ τ ω + 1 :=
      (up_hi τ n ω).trans (add_le_add_right (div_le_self zero_le_one le_add_self) _)
    exact hn.not_ge (hL _ ⟨bot_le,hu⟩).le
  have hl := tendsto_measure_iInter_atTop (μ := P) (fun L => (hs L).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he] at hl
  obtain ⟨L,hL⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  exact ⟨L,le_of_lt hL⟩

theorem RandomPaths.grid_conditional [IsProbabilityMeasure P] [F.IsComplete P]
    (h : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {t : ℝ≥0}
    (hc : ConditionalCompact P F X t) : GridContainment P X τ t := by
  intro ε hε
  have hp := ENNReal.half_pos hε.ne'
  obtain ⟨L,hL⟩ := h.grid_mass hτ hp
  obtain ⟨K,hK,hb⟩ := hc L _ hp
  refine ⟨_,closed_density_profiles hK,?_,Eventually.of_forall fun n => ?_⟩
  · rintro μ ⟨v,_,hv⟩
    exact ⟨v,v.continuous,hv⟩
  have := (up_count τ n).to_subtype
  let B (s : range (up τ n)) :=
    {ω | up τ n ω = s.val} ∩ {ω | ((X s.val ω).mass : ℝ) ≤ L}
  have hm (s : range (up τ n)) : MeasurableSet[F s.val] (B s) := by
    have hs : MeasurableSet[F s.val] {ω | up τ n ω = s.val} := by
      simpa only [WithTop.coe_eq_coe] using (up_stop hτ n).measurableSet_eq s.val
    exact hs.inter (measurableSet_le (Clock.measurable_mass.comp (h.adapted s.val)) measurable_const)
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj =>
      hij (Subtype.ext ((show up τ n ω = i.val from hi.1).symm.trans hj.1))
  have hu : P (⋃ s, B s ∩ BadProfile X s.val t K) ≤ ε / 2 := by
    refine (measure_iUnion_le _).trans ?_
    refine le_trans (tsum_le_tsum fun s => hb s.val (B s) (hm s) (fun ω hw => ?_)) ?_
    · exact NNReal.coe_le_coe.mp (by simpa using (show ((X s.val ω).mass:ℝ) ≤ L from hw.2))
    rw [ENNReal.tsum_mul_left, ← measure_iUnion hd (fun s => F.le _ _ (hm s))]
    exact mul_le_of_le_one_right' (prob_le_one)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hL hu).trans_eq (ENNReal.add_halves ε)))
  intro ω hw
  by_cases hl : (L:ℝ) < (X (up τ n ω) ω).mass
  · exact Or.inl ⟨n,hl⟩
  exact Or.inr (mem_iUnion.mpr ⟨⟨_,mem_range_self ω⟩,⟨rfl,not_lt.mp hl⟩,hw⟩)

end Unified.Shift
