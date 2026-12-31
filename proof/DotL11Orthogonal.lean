import DotL11Gradient

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t : ℝ≥0}
set_option maxHeartbeats 1600000

def ms (P : Measure Ω) (f : Ω → ℝ) := (eLpNorm f 2 P).toReal ^ 2

theorem uniform_ms {Z : ℕ → Ω → ℝ}
    (h : ∀ j, MemLp (Z j) 2 P) {C : ℝ} (hb : ∀ j, ms P (Z j) ≤ C) :
    UniformIntegrable Z 1 P := by
  refine uniform_of_second (fun j => (h j).aestronglyMeasurable)
    (ENNReal.ofReal_ne_top (r:=Real.sqrt C)) ?_
  intro j
  have he : (eLpNorm (Z j) 2 P).toReal ≤ Real.sqrt C := by
    have hx := Real.sqrt_le_sqrt (show (eLpNorm (Z j) 2 P).toReal ^ 2 ≤ C from hb j)
    rwa [Real.sqrt_sq ENNReal.toReal_nonneg] at hx
  simpa only [ENNReal.ofReal_toReal (h j).eLpNorm_ne_top] using ENNReal.ofReal_le_ofReal he

theorem ms_le {x y : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P)
    (h : ∀ᵐ ω ∂P, ‖x ω‖ ≤ ‖y ω‖) : ms P x ≤ ms P y := by
  have ht : ‖hx.toLp _‖ ≤ ‖hy.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h,hx.coeFn_toLp,hy.coeFn_toLp] with ω hw h₁ h₂
    rwa [h₁,h₂]
  have hb := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rwa [Lp.norm_toLp,Lp.norm_toLp] at hb

theorem TimeGrid.separated (p : TimeGrid s t) {i j : Fin p.count} (h : i < j) :
    p.right i ≤ p.left j := by
  have h₀ : i.val + 1 ≤ j.val := h
  have hm (k : ℕ) (h₁ : i.val + 1 ≤ k) (h₂ : k ≤ p.count) :
      p.node (i.val+1) ≤ p.node k := by
    induction h₁ with
    | refl => exact le_rfl
    | @step k _ ih => exact (ih (Nat.le_of_succ_le h₂)).trans (p.ordered k h₂)
  exact hm j.val h₀ j.isLt.le

/-- Square moments add on the actual time grid, including random predictable weights. -/
theorem mesh_orthogonal (p : TimeGrid s t) (U : Fin p.count → Ω → ℝ)
    (hm : ∀ i, Measurable[F (p.right i)] (U i)) (h2 : ∀ i, MemLp (U i) 2 P)
    (hc : ∀ i (z : Ω → ℝ), Measurable[F (p.left i)] z → MemLp z 2 P →
      ∫ ω, z ω * U i ω ∂P = 0) :
    MemLp (fun ω => ∑ i, U i ω) 2 P ∧
    ms P (fun ω => ∑ i, U i ω) = ∑ i, ms P (U i) := by
  let y (i) := (h2 i).toLp (U i)
  have hcross (i j) (hij : i < j) : ⟪y i,y j⟫ = 0 := by
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (hc j (U i)
      ((hm i).mono (F.mono (p.separated hij)) le_rfl) (h2 i))
    filter_upwards [(h2 i).coeFn_toLp,(h2 j).coeFn_toLp] with ω hi hj
    simp only [y,Real.inner_apply,hi,hj,mul_comm]
  have ha : ⇑(∑ i, y i) =ᵐ[P] (fun ω => ∑ i, U i ω) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr fun i => (h2 i).coeFn_toLp] with ω hw
    exact Finset.sum_congr rfl fun i _ => hw i
  have hsum := (Lp.memLp _).ae_eq ha
  refine ⟨hsum,?_⟩
  have he : hsum.toLp _ = ∑ i, y i := Lp.ext (hsum.coeFn_toLp.trans ha.symm)
  unfold ms
  rw [← Lp.norm_toLp _ hsum,he,← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun a : ℝ => a ^ 2) (Lp.norm_toLp _ (h2 i))
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [real_inner_comm]
      exact hcross _ _ h
    exact hcross _ _ h
  · exact fun h => (h (Finset.mem_univ i)).elim

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
