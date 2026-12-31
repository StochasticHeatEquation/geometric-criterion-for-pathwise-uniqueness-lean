import DM34Frame
import MarkedSites

/-! Transfer from coordinates to the killed lattice density. This is
a row-by-row identity, valid including cells outside the finite box. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
variable {A : Set ℝ} {ξ γ : ℝ} {hξ : 0 < ξ} {hg : 0 ≤ γ} {hg' : γ ≤ 1}
    {hn : 0 < n} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {W : Ω → Theory11.Path (sites n)}

def densityGate (n : ℕ) (t x : ℝ) (z : ℝ × ℝ) :=
  if z.1 < t then Theory12.density (box n) n (t-z.1) x z.2 else 0

theorem gate_meas (n : ℕ) (t x : ℝ) : Measurable (densityGate n t x) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (density_joint n (measurable_const.sub measurable_fst) measurable_const measurable_snd)
    measurable_const

theorem gate_bound (n : ℕ) (t x : ℝ) (z : ℝ × ℝ) : ‖densityGate n t x z‖ ≤ n := by
  by_cases h : z.1 < t
  · rw [densityGate,ite_eq_left h,Real.norm_of_nonneg (density_nonneg _ _ (sub_nonneg.mpr h.le) _ _)]
    have ht : 0 ≤ (t-z.1)/(1/(n:ℝ))^2 := div_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)
    have hb := ((prob_mass ht (box n) (Theory12.cell n z.2)).summable.le_tsum
      (Theory12.cell n x) (fun j _ => prob_nonneg ht _ _ j)).trans (mass_le_one ht _ _)
    unfold Theory12.density kernel
    simpa using div_le_div_of_nonneg_right hb (show 0 ≤ 1/(n:ℝ) by positivity)
  · simp [densityGate,h]

omit m in
theorem block_tile (A : Set ℝ) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (W : Ω → Theory11.Path (sites n)) (j : sites n) {s : ℝ≥0} (hs : 0 < s) (ω : Ω) (y : ℝ) :
    block (markedModel A hn hξ hg hg') W j s ω y =
      (tile n j.val).indicator (fun _ =>
        Couple.shifted A ξ γ (midpoint n y) (Theory11.pre (W ω) s j) / (1/n)) y := by
  rw [block,spanCell,model_cell A hn hξ hg hg' j,ite_eq_left hs]
  by_cases hy : y ∈ tile n j.val
  · rw [indicator_of_mem hy,indicator_of_mem hy,mul_one,ampAt,
      marked_coeff A hn hξ hg hg' j hy]
    rfl
  · simp [hy]

omit m in
theorem sum_gate (A : Set ℝ) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (W : Ω → Theory11.Path (sites n)) (i : sites n) {x t : ℝ}
    (hx : Theory12.cell n x = i.val) (ht : t ≤ T) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    (∑ j, semigroup n (t-s) i j * gateAt t (block (markedModel A hn hξ hg hg') W j) s ω y) =
      whiteWeight (densityGate n t x) (coef T A ξ γ (midpoint n) (meshField W)) s ω y := by
  by_cases hu : (s:ℝ) < t
  · have hc : (s:ℝ) ∈ Ico 0 t := ⟨s.coe_nonneg,hu⟩
    by_cases hp : 0 < s
    · have ht' : (s:ℝ) ∈ Ioo 0 (T:ℝ) := ⟨NNReal.coe_pos.mpr hp,hu.trans_le ht⟩
      simp only [whiteWeight,densityGate,ite_eq_left hu,coef,response,window,ite_eq_left ht',
        meshField,cellField,gateAt,before,ite_eq_left hc,block_tile A hn hξ hg hg' W _ hp]
      exact step_row hn i hx (t-s) y (Theory11.pre (W ω) s)
        (fun r => Couple.shifted A ξ γ (midpoint n y) r)
    · have hz : s = 0 := le_bot_iff.mp (not_lt.mp hp)
      subst s
      simp [whiteWeight,densityGate,coef,response,window,gateAt,before,block,
        Couple.shifted,Set.indicator]
  · simp [whiteWeight,densityGate,gateAt,before,hu]

theorem physical_row [F.IsComplete P] [F.IsRightContinuous]
    (h : Theory11.After (markedModel A hn hξ hg hg') N (fun _ => 0) (T+T) K
      (fun _ => seed n μ) W) (sz : ∃ G, Theory11.Covers P W 0 (T+T) G)
    (hK : 0 < K) (hs : CoversActive (markedModel A hn hξ hg hg') S T)
    {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) (x : ℝ) :
    Mixed N S K (fun ω => stair (W ω t.toNNReal) x - startValue n μ t x)
      (whiteWeight (densityGate n t x) (coef T A ξ γ (midpoint n) (meshField W))) := by
  unfold startValue
  rw [← seed_integral hn μ t x]
  by_cases hx : Theory12.cell n x ∈ sites n
  · let i : sites n := ⟨Theory12.cell n x,hx⟩
    have hi : Theory12.cell n x = i.val := rfl
    refine (vector_read h sz hK hs rfl ht i).congr (ae_of_all _ fun ω => ?_) ?_
    · simp only [stair_inside hi,traj]
    · funext s ω y
      exact (sum_gate A hn hξ hg hg' W i hi ht.2 s ω y).symm
  · refine (mixed_zero N S K).congr (ae_of_all _ fun ω => ?_) ?_
    · simp [stair_outside hx]
    · funext s ω y
      simp [whiteWeight,densityGate,kernel_out _ (.inr hx)]

end Unified.Laplace30.DualOrder.Mesh
