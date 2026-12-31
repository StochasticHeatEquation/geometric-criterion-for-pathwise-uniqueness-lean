import Unified.Theory07.DyadicPlan

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {Q : Measure PathR} [IsProbabilityMeasure Q]

variable {u K q x : ℝ} {J i n : ℕ}

theorem v_nonneg (hi : i ≤ J) : 0 ≤ v J i := sub_nonneg.mpr (s_anti hi)

theorem switch_lt (hi : 1 ≤ i) (J : ℕ) : v J i < v J (i-1) := by
  unfold v
  rw [s_prev hi]
  linarith [s_pos i]

theorem switch_pos (hi : i ∈ Finset.Icc 1 J) : 0 < v J (i-1) :=
  (v_nonneg (Finset.mem_Icc.mp hi).2).trans_lt (switch_lt (Finset.mem_Icc.mp hi).1 J)

omit [IsProbabilityMeasure P] in
theorem eval_no_atom (h : IsBrownianReal W P) (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂P, W t ω ≠ a := by
  have hm := (h.hasLaw_eval t).measure_eq (p := fun z => z = a) (measurableSet_singleton a)
  have hz : P {ω | W t ω = a} = 0 :=
    hm.trans (gaussianReal_absolutelyContinuous 0 ht.ne' (measure_singleton a))
  simpa [ae_iff] using hz

omit [IsProbabilityMeasure P] in
theorem boundary_clear (h : IsBrownianReal W P) (ht : 0 < t) (x r : ℝ) :
    ∀ᵐ ω ∂P, |x + W t ω| ≠ r := by
  filter_upwards [eval_no_atom h ht (r-x),eval_no_atom h ht (-r-x)] with ω hp hn
  rcases le_total 0 (x + W t ω) with he|he
  · rw [abs_of_nonneg he]
    exact fun h => hp (by linarith)
  · rw [abs_of_nonpos he]
    exact fun h => hn (by linarith)

def clear (J : ℕ) (K q x : ℝ) (w : PathR) :=
  ∀ i ∈ Finset.Icc 1 J, |x + w (v J (i-1)).toNNReal| ≠ radius K q i

omit [IsProbabilityMeasure P] in
theorem clear_ae (h : IsBrownianReal W P) (J : ℕ) (K q x : ℝ) :
    ∀ᵐ ω ∂P, clear J K q x (pathOf W ω) := by
  have ha : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc 1 J,
      |x + W (v J (i-1)).toNNReal ω| ≠ radius K q i := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    exact boundary_clear h (Real.toNNReal_pos.mpr (switch_pos hi)) _ _
  filter_upwards [ha,pathOf_ae h] with ω hw he i hi
  rw [he]
  exact hw i hi

theorem switch_le (hi : i ∈ Finset.Icc 1 J) (w : PathR) (x r : ℝ)
    (hu : v J (i-1) ≤ u)
    (hs : ∀ t : ℝ≥0, v J i ≤ (t : ℝ) → (t : ℝ) ≤ u → (t : ℝ) < v J (i-1) → |x + w t| < r) :
    |x + w (v J (i-1)).toNNReal| ≤ r := by
  let a := (v J i).toNNReal
  let b := (v J (i-1)).toNNReal
  have ha : (a : ℝ) = v J i := Real.coe_toNNReal _ (v_nonneg (Finset.mem_Icc.mp hi).2)
  have hb : (b : ℝ) = v J (i-1) := Real.coe_toNNReal _ (switch_pos hi).le
  have hab : a < b := by
    change (a : ℝ) < b
    rw [ha,hb]
    exact switch_lt (Finset.mem_Icc.mp hi).1 J
  have hc : IsClosed {t : ℝ≥0 | |x + w t| ≤ r} :=
    isClosed_le (continuous_const.add w.continuous).abs continuous_const
  have hin : Ico a b ⊆ {t : ℝ≥0 | |x + w t| ≤ r} := by
    intro t ht
    have h1 : v J i ≤ (t : ℝ) := ha.symm.le.trans ht.1
    have h2 : (t : ℝ) < v J (i-1) := lt_of_lt_of_eq (show (t : ℝ) < b from ht.2) hb
    exact (hs t h1 (h2.le.trans hu) h2).le
  have he := closure_minimal hin hc
  rw [closure_Ico hab.ne] at he
  exact he (right_mem_Icc.mpr hab.le)

theorem switch_upgrade {w : PathR} (hc : clear J K q x w)
    (hs : ∀ i ∈ Finset.Icc 1 J, ∀ t ∈ stage J i u, |x + w t| < radius K q i) :
    allClosed J u K q x w J := by
  intro i hi t ht
  rcases ht.2.2.lt_or_eq with hlt|he
  · exact hs i hi t ⟨ht.1,ht.2.1,Or.inl hlt⟩
  have ht' : t = (v J (i-1)).toNNReal := by rw [← he,Real.toNNReal_coe]
  rw [ht']
  exact lt_of_le_of_ne (switch_le hi w x _ (he.symm.le.trans ht.2.1) (fun t a b c =>
    hs i hi t ⟨a,b,Or.inl c⟩)) (hc i hi)

theorem stage_subset_closed (J i : ℕ) (u : ℝ) : stage J i u ⊆ closedStage J i u := by
  rintro t ⟨hl,hu,hr⟩
  refine ⟨hl,hu,?_⟩
  rcases hr with hr|⟨rfl,he⟩
  · exact hr.le
  · exact he.le

omit [IsProbabilityMeasure P] in
theorem stage_equiv (h : IsBrownianReal W P) (J : ℕ) (u K q x : ℝ) :
    (failure (fun _ => x) W J u K q)ᶜ =ᵐ[P]
      {ω | through (plan J u K q J) x (pathOf W ω)} := by
  filter_upwards [pathOf_ae h,clear_ae h J K q x,h.eval_zero_ae_eq_zero] with ω hw hc hz
  change ω ∉ failure _ _ _ _ _ _ ↔ through _ _ _
  rw [stay_iff,plan_start _ ((hw 0).trans hz)]
  constructor
  · intro hs
    apply switch_upgrade hc
    intro i hi t ht
    rw [hw]
    exact hs i hi t ht
  · intro hs i hi t ht
    rw [← hw]
    exact hs i hi t (stage_subset_closed J i u ht)

omit [IsProbabilityMeasure P] in
theorem terminal_ae (h : IsBrownianReal W P) (J : ℕ) (u K q x : ℝ) :
    (halfFailure (fun _ => x) W J u K q)ᶜ =ᵐ[P] (failure (fun _ => x) W J u K q)ᶜ := by
  filter_upwards [pathOf_ae h,clear_ae h J K q x] with ω hw hc
  constructor
  · intro hhalf
    apply stay_iff.mpr
    intro i hi t ht
    have hs (t : ℝ≥0) (ha : v J i ≤ (t : ℝ)) (hb : (t : ℝ) ≤ u)
        (hc' : (t : ℝ) < v J (i-1)) : |x + pathOf W ω t| < radius K q i := by
      rw [hw]
      exact lt_of_not_ge fun he => hhalf (mem_iUnion₂.mpr ⟨i,hi,t,⟨ha,hb,hc'⟩,he⟩)
    rw [← hw]
    rcases ht.2.2 with hl|⟨rfl,he⟩
    · exact hs t ht.1 ht.2.1 hl
    have ht' : t = (v J 0).toNNReal := by rw [← he,Real.toNNReal_coe]
    rw [ht']
    exact lt_of_le_of_ne (switch_le hi _ _ _ (he.symm.le.trans ht.2.1) hs) (hc 1 hi)
  · exact fun hf he => hf (half_subset _ _ _ _ _ _ he)

#print axioms v_nonneg
#print axioms switch_lt
#print axioms switch_pos
#print axioms eval_no_atom
#print axioms boundary_clear
#print axioms clear_ae
#print axioms switch_le
#print axioms switch_upgrade
#print axioms stage_subset_closed
#print axioms stage_equiv
#print axioms terminal_ae
end Unified.Theory07.Killing
