import Unified.Theory12.LocalRays

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def nearPast (n i : ℕ) (t : ℝ≥0) : Prop :=
  t = 0 ∨ denseSeq ℝ≥0 i < t ∧ (t : ℝ) < denseSeq ℝ≥0 i + 1/((n:ℝ)+1)

theorem near_exists (n : ℕ) (t : ℝ≥0) : ∃ i, nearPast n i t := by
  by_cases ht : t = 0
  · exact ⟨0,Or.inl ht⟩
  have h0 : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
  have ha : ((t:ℝ)-1/((n:ℝ)+1)).toNNReal < t :=
    NNReal.coe_lt_coe.mp (by
      rw [Real.coe_toNNReal']
      exact max_lt (sub_lt_self _ (by positivity)) (NNReal.coe_pos.mpr h0))
  obtain ⟨_,⟨i,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between ha
  exact ⟨i,Or.inr ⟨hu,sub_lt_iff_lt_add.mp ((Real.le_coe_toNNReal _).trans_lt
    (NNReal.coe_lt_coe.mpr hl))⟩⟩

open Classical in
def nearIndex (n : ℕ) (t : ℝ≥0) := Nat.find (near_exists n t)

open Classical in
theorem near_spec (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0) :
    denseSeq ℝ≥0 (nearIndex n t) < t ∧ (t : ℝ) < denseSeq ℝ≥0 (nearIndex n t) + 1/((n:ℝ)+1) :=
  (Nat.find_spec (near_exists n t)).resolve_left ht

theorem near_limit {t : ℝ≥0} (ht : t ≠ 0) :
    Tendsto (fun n => denseSeq ℝ≥0 (nearIndex n t)) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_const_nhds (x := (t:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (sub_lt_iff_lt_add.mpr (near_spec n ht).2).le)
    (fun n => NNReal.coe_le_coe.mpr (near_spec n ht).1.le)

theorem past_meas {Y : ℝ≥0 → Ω → ℝ} (h : Adapted F Y) (i : ℕ) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω =>
      if denseSeq ℝ≥0 i < p.1 then Y (denseSeq ℝ≥0 i) p.2 else 0) := by
  intro S hS
  by_cases hz : (0:ℝ) ∈ S
  · convert (measurableSet_predictable_Ioi_prod (h (denseSeq ℝ≥0 i) hS.compl)).compl using 1
    ext p
    by_cases hp : denseSeq ℝ≥0 i < p.1 <;> simp [hp,hz]
  · convert measurableSet_predictable_Ioi_prod (h (denseSeq ℝ≥0 i) hS) using 1
    ext p
    by_cases hp : denseSeq ℝ≥0 i < p.1 <;> simp [hp,hz]

theorem continuous_pred {Y : ℝ≥0 → Ω → ℝ} (h : Adapted F Y)
    (hc : ∀ ω, Continuous (fun t => Y t ω)) :
    Measurable[F.predictable] (Function.uncurry Y) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let f (i : ℕ) (p : ℝ≥0 × Ω) :=
    if denseSeq ℝ≥0 i < p.1 then Y (denseSeq ℝ≥0 i) p.2 else 0
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := Picard.predictable_time (F := F)
  have hf (n) : Measurable (fun p : ℝ≥0 × Ω => f (nearIndex n p.1) p) := by
    refine Measurable.find (p := fun i p => nearPast n i p.1) (f := f)
      (past_meas h) ?_ (fun p => near_exists n p.1)
    exact fun i => (measurableSet_eq_fun ht measurable_const).union
      ((measurableSet_lt measurable_const ht).inter
        (measurableSet_lt (NNReal.continuous_coe.measurable.comp ht) measurable_const))
  have hz : Measurable (fun p : ℝ≥0 × Ω => Y 0 p.2) := by
    intro S hS
    have he := h 0 hS
    convert (measurableSet_predictable_singleton_bot_prod he).union
      (measurableSet_predictable_Ioi_prod he) using 1
    ext p
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ p.1 from bot_le) with hp | hp <;> simp [hp]
  refine measurable_of_tendsto_metrizable (f := fun n p =>
    if p.1 = 0 then Y 0 p.2 else f (nearIndex n p.1) p) (fun n => Measurable.ite
    (measurableSet_eq_fun ht (measurable_const (a := 0))) hz (hf n)) ?_
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.1 = 0
  · simp [hp,Function.uncurry]
  · refine ((hc p.2).continuousAt.tendsto.comp (near_limit hp)).congr' ?_
    exact Eventually.of_forall fun n => by simp [hp,f,(near_spec n hp).1]

end Unified.Theory12
