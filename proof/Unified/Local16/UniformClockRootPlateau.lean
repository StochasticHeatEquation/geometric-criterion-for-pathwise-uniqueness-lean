import Unified.Local16.UniformClockRootClock

/- The exact identity at a closed first hit. The time atom at every single
   path-dependent endpoint disappears only inside the Lebesgue integral. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Local16.ClockRoot
open RootAux
variable {Ω : Type*} {T t : ℝ≥0} {a : ℝ} {v : Paths.Field Ω} {m : ℝ≥0∞}

theorem restrict_le_time (ht : t ≤ T) :
    (Clock.spaceTime T).restrict {z : ℝ × ℝ | z.1 ≤ (t:ℝ)} = Clock.spaceTime t := by
  unfold Clock.spaceTime
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const)]
  congr 1
  ext p
  exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,trivial⟩,
    fun h => ⟨h.1.2,⟨⟨h.1.1,h.1.2.trans (NNReal.coe_le_coe.mpr ht)⟩,trivial⟩⟩⟩

theorem B_min {ω : Ω} (hf : accrued a v ω T ≠ ∞) :
    B T a v m ω = min m (accrued a v ω T) := by
  refine le_antisymm (le_min (cap_B ω) (accrued_mono a v ω (hit_le ω))) ?_
  let τ := hit T a v m ω
  let ν := (Clock.spaceTime T).withDensity (Clock.power v a ω)
  have he (t : ℝ≥0) (ht : t ≤ T) :
      ν {z : ℝ × ℝ | z.1 ≤ (t:ℝ)} = accrued a v ω t := by
    rw [withDensity_apply _ (measurableSet_le measurable_fst measurable_const),
      restrict_le_time ht]
    rfl
  let S (n : ℕ) := {z : ℝ × ℝ | z.1 ≤ (τ:ℝ) + 1 / (n+1:ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_fst measurable_const
  have hm : Antitone S := fun i j hij _ hz => le_trans hz
    (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity : (0:ℝ) < i+1)
      (add_le_add (Nat.cast_le.mpr hij : (i:ℝ) ≤ j) le_rfl)))
  have hn : ν univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hf
  have ht := tendsto_measure_iInter_atTop (μ:=ν) (fun n => (hs n).nullMeasurableSet)
    hm ⟨0,ne_top_of_le_ne_top hn (measure_mono (subset_univ _))⟩
  have hi : (⋂ n, S n) = {z : ℝ × ℝ | z.1 ≤ (τ:ℝ)} := by
    ext z
    rw [mem_iInter]
    constructor
    · intro hz
      by_contra h
      change ¬ z.1 ≤ (τ:ℝ) at h
      obtain ⟨n,h₁⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h))
      exact (add_lt_of_lt_sub_left h₁).not_ge (hz n)
    · intro hz n
      exact le_trans (show z.1 ≤ (τ:ℝ) from hz) (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/(n+1:ℝ)))
  rw [hi,he τ (hit_le ω)] at ht
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hτ : τ < ((τ:ℝ) + 1 / (n+1:ℝ)).toNNReal :=
    NNReal.coe_lt_coe.mp ((lt_add_of_pos_right _ (by positivity)).trans_le
      (Real.le_coe_toNNReal _))
  have hne : T ∈ hitSet T (accrued a v ω) m := Or.inl rfl
  obtain ⟨r,hr,hr'⟩ := (csInf_lt_iff (OrderBot.bddBelow _) ⟨T,hne⟩).mp hτ
  have hrt := Real.lt_toNNReal_iff_coe_lt.mp hr'
  have hle : {z : ℝ × ℝ | z.1 ≤ (r:ℝ)} ⊆ S n := fun z hz => le_trans (show z.1 ≤ (r:ℝ) from hz) hrt.le
  have hrT : r ≤ T := hr.elim (fun h => h.le) (fun h => h.1)
  refine le_trans ?_ (measure_mono (μ:=ν) hle)
  rw [he r hrT]
  rcases hr with h|h
  · rw [h]; exact min_le_right _ _
  · exact (min_le_left _ _).trans h.2

theorem closed_hit {ω : Ω} (hf : accrued a v ω T ≠ ∞) (ht : t < T) :
    hit T a v m ω ≤ t ↔ m ≤ accrued a v ω t := by
  constructor
  · intro hs
    have hh : m ≤ accrued a v ω T := le_of_not_gt fun h =>
      ht.not_ge ((first_top (accrued_mono a v ω) h).symm.le.trans hs)
    exact (min_eq_left hh).symm.le.trans ((B_min hf).symm.le.trans (accrued_mono a v ω hs))
  · intro hr
    exact csInf_le (OrderBot.bddBelow _) (show t ∈ hitSet T (accrued a v ω) m from
      Or.inr ⟨ht.le,hr⟩)

end Unified.Local16.ClockRoot
