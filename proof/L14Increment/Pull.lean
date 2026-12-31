import L14Increment.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


namespace Shuffle

variable (S : Shuffle a F) (D : MarkedPRM a P F)
    {g f : Ω × Point → ℝ}

def pull (g : Ω × Point → ℝ) (z : Ω × Point) := g (z.1,S.f z.1 z.2)

theorem pull_pred (h : MarkedPredictable F g) : MarkedPredictable F (S.pull g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let Y (z : (ℝ≥0 × Ω) × ℝ × ℝ) := S.f z.1.2 (z.1.1,z.2)
  have my : Measurable (fun z => (Y z).2.1) := S.pred _ (measurable_snd.fst)
  have mz : Measurable (fun z => (Y z).2.2) := S.pred _ (measurable_snd.snd)
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => g (z.1.2,z.1.1,z.2)) := h
  have p := hm.comp (measurable_fst.prodMk (my.prodMk mz))
  change Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => g (z.1.2,Y z))
  convert p using 1
  funext z
  exact congrArg (fun y => g (z.1.2,y)) (Prod.ext (S.time _ _) rfl)

theorem pull_window (h : SimpleWindow a F g) : SimpleWindow a F (S.pull g) := by
  obtain ⟨W,hW⟩ := S.outside
  obtain ⟨C,hC⟩ := h.support
  refine ⟨S.pull_pred h.pred,⟨_,fun z => h.bounded.choose_spec (z.1,S.f z.1 z.2)⟩,
    ⟨⟨C.carrier ∪ W.carrier,C.measurable.union W.measurable,ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨C.finite,W.finite⟩) (measure_union_le _ _)⟩,?_⟩⟩
  intro z hz
  rw [pull,hW z.1 z.2 (fun h => hz (Or.inr h))]
  exact hC _ (fun h => hz (Or.inl h))

theorem pull_value [F.IsComplete P] (h : MarkedPredictable F g) (t : ℝ≥0) (ω : Ω) :
    D.value (S.pull g) t ω = (S.driver D).value g t ω :=
  S.raw_value D (g:=fun z => g (ω,z))
    (h.measurable.comp (measurable_const.prodMk measurable_id)) t ω

def diff (g f : Ω × Point → ℝ) (z : Ω × Point) := max (S.pull g z - f z) 0

theorem diff_window (h : SimpleWindow a F g) (l : SimpleWindow a F f) :
    SimpleWindow a F (S.diff g f) := by
  have u := S.pull_window h
  obtain ⟨M,hM⟩ := u.bounded
  obtain ⟨N,hN⟩ := l.bounded
  obtain ⟨A,hA⟩ := u.support
  obtain ⟨B,hB⟩ := l.support
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have mu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => S.pull g (z.1.2,z.1.1,z.2)) := u.pred
  have ml : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => f (z.1.2,z.1.1,z.2)) := l.pred
  refine ⟨(mu.sub ml).max measurable_const,⟨M+N,?_⟩,⟨⟨A.carrier ∪ B.carrier,
    A.measurable.union B.measurable,ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨A.finite,B.finite⟩) (measure_union_le _ _)⟩,?_⟩⟩
  · intro z
    rw [diff,Real.norm_of_nonneg (le_max_right ..)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (hM z) (hN z)))
  intro z hz
  rw [diff,hA z (fun h => hz (Or.inl h)),hB z (fun h => hz (Or.inr h)),sub_self,max_self]

theorem diff_value [F.IsComplete P] (h : SimpleWindow a F g) (l : SimpleWindow a F f)
    (le : ∀ᵐ ω ∂P, ∀ z, f (ω,z) ≤ S.pull g (ω,z)) :
    ∀ᵐ ω ∂P, ∀ t, D.value (S.diff g f) t ω = (S.driver D).value g t ω - D.value f t ω := by
  filter_upwards [le,D.value_sub (S.pull_window h) l] with ω ho he t
  have e : (fun z => S.diff g f (ω,z)) = (fun z => (S.pull g - f) (ω,z)) :=
    funext fun z => max_eq_left (sub_nonneg.mpr (ho z))
  rw [← S.pull_value D h.pred,← he,MarkedPRM.value,MarkedPRM.value,e]

end Shuffle

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Shuffle.pull_window
#print axioms SHEUnified.L14Increment.Shuffle.pull_value
#print axioms SHEUnified.L14Increment.Shuffle.diff_window
#print axioms SHEUnified.L14Increment.Shuffle.diff_value
