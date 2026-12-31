import Unified.Laplace30.ShortBox
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

def smallError (d : ℕ → ℝ) (n : ℕ) := min (d n) 1 * (1 / ((n:ℝ)+1))

theorem smallError_limits {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) :
    (∀ n, 0 < smallError d n) ∧ Tendsto (smallError d) atTop (𝓝 0) ∧
      Tendsto (fun n => smallError d n / d n) atTop (𝓝 0) := by
  have hp (n : ℕ) : 0 < smallError d n :=
    mul_pos (lt_min (hd n) zero_lt_one) (by positivity)
  have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (hp n).le) (fun n => ?_),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (div_pos (hp n) (hd n)).le) (fun n => ?_)⟩
  · exact mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  · rw [div_le_iff₀ (hd n),mul_comm _ (d n)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

theorem simultaneous_box {ι : Type*} [Finite ι] {α : ℝ}
    (E : ι → Regularization α → Prop)
    (h : ∀ i, ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ r : Regularization α,
      r.ξ ≤ ξ → Icc (-R) R ⊆ r.D → E i r) :
    ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ r : Regularization α,
      r.ξ ≤ ξ → Icc (-R) R ⊆ r.D → ∀ i, E i r := by
  classical
  let _ := Fintype.ofFinite ι
  suffices g : ∀ s : Finset ι, ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ r : Regularization α,
      r.ξ ≤ ξ → Icc (-R) R ⊆ r.D → ∀ i ∈ s, E i r by
    obtain ⟨ξ,R,hξ,hR,hp⟩ := g Finset.univ
    exact ⟨ξ,R,hξ,hR,fun r hx hr i => hp r hx hr i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨ξ,R,hξ,hR,hp⟩ := ih
    obtain ⟨η,A,hη,hA,hq⟩ := h i
    refine ⟨min ξ η,max R A,lt_min hξ hη,hR.trans_le (le_max_left ..),?_⟩
    intro r hx hr j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hq r (le_min_iff.mp hx).2 ((Icc_subset_Icc (neg_le_neg (le_max_right _ _))
        (le_max_right _ _)).trans hr)
    · exact hp r (le_min_iff.mp hx).1 ((Icc_subset_Icc (neg_le_neg (le_max_left _ _))
        (le_max_left _ _)).trans hr) j hj

end Unified.Laplace30
