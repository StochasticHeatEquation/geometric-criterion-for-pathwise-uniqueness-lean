import Unified.Local16.Arrival
import Unified.Local16.Test
import Unified.Local16.Atom

/-! Counting a predictable set on a deterministic finite window. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem integer_count {N : Measure Point} (h : ∀ᵐ p ∂N, N {p} = 1)
    (n : ℕ) {A : Set Point} (ha : MeasurableSet A) (hn : N A ≤ n) :
    ∃ k : ℕ, N A = k := by
  induction n generalizing A with
  | zero => exact ⟨0,le_antisymm hn (by simp)⟩
  | succ n ih =>
    by_cases hz : N A = 0
    · exact ⟨0,by simp [hz]⟩
    have : NeZero (N.restrict A) := ⟨fun he => hz (by
      simpa using congrArg (fun M : Measure Point => M univ) he)⟩
    obtain ⟨p,hp,h₁⟩ := ((ae_restrict_mem ha).and (ae_restrict_of_ae h)).exists
    have hs : {p} ⊆ A := singleton_subset_iff.mpr hp
    have he : N A = N (A \ {p}) + 1 := by
      have hd : Disjoint (A \ {p}) {p} := disjoint_left.mpr fun _ h h' => h.2 h'
      rw [← h₁,← measure_union hd
        (measurableSet_singleton _),union_comm,union_sdiff_cancel hs]
    rw [he,Nat.cast_succ] at hn
    obtain ⟨k,hk⟩ := ih (ha.diff (measurableSet_singleton _))
      ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hn)
    exact ⟨k+1,by rw [he,hk,Nat.cast_add,Nat.cast_one]⟩

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem unit_singletons : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, D.N ω {p} = 1 := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [time_simple D,D.unit_atoms,hz] with ω hs hu h
  filter_upwards [hu,measure_eq_zero_iff_ae_notMem.mp h] with p hp ht
  have hi := hs p.1 (pos_of_ne_zero ht)
  have he : ({p} : Set Point) ⊆ {q : Point | q.1 = p.1} := singleton_subset_iff.mpr rfl
  exact le_antisymm ((measure_mono he).trans hi) hp

namespace Test
variable (w : Test a F)

def chosen (ω : Ω) := {p : Point | w.k (ω,p) = 1}

theorem chosen_meas (ω : Ω) : MeasurableSet (w.chosen ω) :=
  measurableSet_eq_fun (w.pred.measurable.comp measurable_prodMk_left) measurable_const

theorem chosen_subset (ω : Ω) : w.chosen ω ⊆ w.A.carrier := by
  intro p h
  by_contra he
  exact zero_ne_one ((w.supp (ω,p) he).symm.trans h)

def census (T : ℝ≥0) (ω : Ω) :=
  ((D.N ω).restrict (w.chosen ω ∩ before T)).map Prod.fst

theorem census_Iic (T t : ℝ≥0) (ω : Ω) :
    w.census D T ω (Iic t) = D.N ω (w.chosen ω ∩ before (min t T)) := by
  rw [census,Measure.map_apply measurable_fst measurableSet_Iic,Measure.restrict_apply
    (measurable_fst measurableSet_Iic)]
  congr 1
  ext p
  simp only [mem_inter_iff,mem_preimage,mem_Iic,before,mem_ofPred_eq,le_min_iff]
  tauto

theorem census_full (T : ℝ≥0) (ω : Ω) :
    w.census D T ω (Iic T) = w.census D T ω univ := by
  rw [w.census_Iic,min_self,census,Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

theorem census_integer (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (w.census D T ω) ∧
      ∀ t, ∃ k : ℕ, w.census D T ω (Iic t) = k := by
  filter_upwards [unit_singletons D,D.version w.A] with ω h he
  have hb (t) : D.N ω (w.chosen ω ∩ before t) ≤ D.count w.A ω :=
    (measure_mono (inter_subset_left.trans (w.chosen_subset ω))).trans_eq he
  constructor
  · constructor
    rw [← w.census_full,w.census_Iic]
    exact (hb _).trans_lt (ENNReal.natCast_lt_top _)
  · intro t
    rw [w.census_Iic]
    exact integer_count h _ ((w.chosen_meas ω).inter (before_meas _)) (hb _)

theorem count_predictable [F.IsComplete P] : Adapted F (w.count D) := by
  intro t
  have he : w.mass t = fun ω => (Real.exp (-1))⁻¹ * area a w.k t ω := by
    funext ω
    unfold mass area
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    rcases w.binary (ω,p) with h | h
    · simp [h]
    · dsimp only
      rw [h,psi,sub_add_cancel,inv_mul_cancel₀ (Real.exp_pos _).ne']
  rw [w.count_eq,he]
  exact (D.value_adapted w.simple t).add (measurable_const.mul (area_adapted w.pred a t))

theorem count_eq_measure (t : ℝ≥0) (ω : Ω) :
    w.count D t ω = (D.N ω (w.chosen ω ∩ before t)).toReal := by
  have he : (fun p => w.k (ω,p)) = (w.chosen ω).indicator (fun _ => (1:ℝ)) := by
    funext p
    rcases w.binary (ω,p) with h | h <;> simp [chosen,h]
  rw [count,he]
  change (∫ p, (w.chosen ω).indicator (1 : Point → ℝ) p ∂(D.N ω).restrict (before t)) = _
  rw [integral_indicator_one (w.chosen_meas ω),measureReal_def,
    Measure.restrict_apply (w.chosen_meas ω)]

def occurs (T : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ w.census D T ω (Iic T)}

def nth (T : ℝ≥0) (n : ℕ) (ω : Ω) := arrival (w.census D T ω) n

theorem nth_le (T : ℝ≥0) (n : ℕ) (ω : Ω) (h : ω ∈ w.occurs D T n) :
    w.nth D T n ω ≤ T :=
  csInf_le (show BddBelow {t | ((n+1 : ℕ) : ℝ≥0∞) ≤ w.census D T ω (Iic t)}
    from ⟨0,fun _ _ => bot_le⟩) h

variable [F.IsComplete P]

theorem nth_event (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet[F t] (w.occurs D T n ∩ {ω | w.nth D T n ω ≤ t}) := by
  have hm : MeasurableSet[F t] {ω | ((n+1 : ℕ) : ℝ) ≤ w.count D (min t T) ω} :=
    F.mono (min_le_left t T) _ (measurableSet_le measurable_const (w.count_predictable D _))
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  filter_upwards [w.census_integer D T] with ω hw
  let _ := hw.1
  simp only [mem_inter_iff,mem_ofPred_eq,occurs,nth,rank_iff (w.census_full D T ω),
    w.count_eq_measure,← w.census_Iic D T t ω]
  rw [← ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) (measure_ne_top _ _),
    ENNReal.toReal_natCast]

theorem occurs_meas (T : ℝ≥0) (n : ℕ) : MeasurableSet (w.occurs D T n) := by
  have h := F.le T _ (w.nth_event D T n T)
  rwa [inter_eq_self_of_subset_left (show w.occurs D T n ⊆ {ω | w.nth D T n ω ≤ T}
    from w.nth_le D T n)] at h

end Test
end Unified.Local16
