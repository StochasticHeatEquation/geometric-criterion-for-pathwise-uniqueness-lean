import DM34Spatial

/-! Discrete readouts on the open slab and at its actual terminal time.
No event deleting large points is imposed on the truncated system. -/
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

theorem impulse_gate (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Theory12.slab T) (s : ℝ≥0) (y : ℝ) :
    gridImpulse n T s y p = densityGate n p.1 p.2 (s,y) := by
  by_cases ht : (s : ℝ) < p.1
  · have he : p + (-(s:ℝ),(0:ℝ)) ∈ Theory12.slab T :=
      ⟨⟨by change 0 < p.1 + -(s:ℝ); linarith,
        by change p.1 + -(s:ℝ) < T; linarith [s.coe_nonneg,hp.1.2]⟩,mem_univ _⟩
    simp only [gridImpulse,indicator_of_mem he,Prod.fst_add,Prod.snd_add,add_zero,
      densityGate,ite_eq_left ht,sub_eq_add_neg]
  · have he : p + (-(s:ℝ),(0:ℝ)) ∉ Theory12.slab T := by
      intro hx
      exact ht (by linarith [show 0 < p.1 + -(s:ℝ) from hx.1.1])
    simp [gridImpulse,he,densityGate,ht]

omit m in
theorem bind_eq (n : ℕ) (A : Set ℝ) (ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Theory12.slab T) :
    bindRow (gridImpulse n T) p (emit A ξ γ (midpoint n ∘ loc) (frame T u)) =
      whiteWeight (densityGate n p.1 p.2) (coef T A ξ γ (midpoint n) u) := by
  funext s ω y
  simp only [bindRow,impulse_gate n hp,emit,Function.comp_apply,loc,frame_value,
    Real.toNNReal_coe,whiteWeight,coef,response,window]

variable [F.IsComplete P] [F.IsRightContinuous]
theorem grid_row (h : Theory11.After (markedModel A hn hξ hg hg') N (fun _ => 0) (T+T) K
      (fun _ => seed n μ) W) (sz : ∃ G, Theory11.Covers P W 0 (T+T) G)
    (hK : 0 < K) (hs : CoversActive (markedModel A hn hξ hg hg') S T)
    (ha : Convex ℝ A) :
    GridRow N S hK μ n T (frame T (meshField W))
      (emit A ξ γ (midpoint n ∘ loc) (frame T (meshField W))) := by
  filter_upwards [left_plane h] with p he hp
  rw [bind_eq n A ξ γ _ hp]
  have hm := physical_row h sz hK hs (t := p.1) ⟨hp.1.1.le,hp.1.2.le⟩ p.2
  have i := coef_mem (T := T) ha hξ hg hg' (midpoint_meas n) (mesh_pred h hn) (mesh_mem h hn sz)
  refine (Mixed.congr hm ?_ rfl).read hK
    (white_pred (gate_meas n p.1 p.2)
      (coef_pred ha (midpoint_meas n) (mesh_pred h hn))) ?_
  · filter_upwards [he hp] with ω hw
    simp only [row,frame_value,ite_eq_left hp.1,meshField,cellField,hw]
  · exact weight_L2 (gate_meas n _ _) (gate_bound n _ _)
      (q := fun z : Base Ω => (time z,z.2)) (time_meas.prodMk measurable_snd) i

theorem terminal_mixed (h : Theory11.After (markedModel A hn hξ hg hg') N (fun _ => 0) (T+T) K
      (fun _ => seed n μ) W) (sz : ∃ G, Theory11.Covers P W 0 (T+T) G)
    (hK : 0 < K) (hs : CoversActive (markedModel A hn hξ hg hg') S T)
    (g : ℝ →ᵇ ℝ) :
    Mixed N S K (fun ω => observe g (cellMeasure hn (W ω T)) - factor n T μ g)
      (whiteWeight (fun q => if q.1 < (T:ℝ) then test n (T-q.1) g q.2 else 0)
        (coef T A ξ γ (midpoint n) (meshField W))) := by
  have hp := positive h hK (show 0 ≤ seed n μ from fun i =>
    div_nonneg measureReal_nonneg (by positivity)) (show T ≤ T+T from le_self_add)
  have hr := mixed_sum N S K Finset.univ _ _ fun j : sites n =>
    (physical_row h sz hK hs (t := T) ⟨T.coe_nonneg,le_rfl⟩ (anchor j)).scale
      (∫ x in tile n j.val, g x)
  refine hr.congr ?_ ?_
  · filter_upwards [hp] with ω hw
    simp only [observe_cell hn _ hw,← factor_sites,startValue,← seed_integral hn μ,
      Real.toNNReal_coe,stair_inside (anchor_cell hn _),mul_sub,Finset.sum_sub_distrib]
  · funext s ω y
    by_cases hs' : (s : ℝ) < T
    · simp only [whiteWeight,densityGate,ite_eq_left hs',← mul_assoc,← Finset.sum_mul,row_test hn]
    · simp [whiteWeight,densityGate,hs']

theorem mesh_read {W : Ω → Theory11.Path (sites (n+1))}
    (h : Theory11.After (markedModel A (Nat.succ_pos n) hξ hg hg') N (fun _ => 0) (T+T) K
      (fun _ => seed (n+1) μ) W) (sz : ∃ G, Theory11.Covers P W 0 (T+T) G)
    (hK : 0 < K) (hs : CoversActive (markedModel A (Nat.succ_pos n) hξ hg hg') S T)
    (ha : Convex ℝ A) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, observe g (cellMeasure (Nat.succ_pos n) (W ω T)) =
      factor (n+1) T μ g +
        compensated N hK (strip_le S) (grid_meas n T g) (grid_bound n T g)
        (coef_pred ha (midpoint_meas (n+1)) (mesh_pred h (Nat.succ_pos n)))
        (coef_mem ha hξ hg hg' (midpoint_meas (n+1)) (mesh_pred h (Nat.succ_pos n))
          (mesh_mem h (Nat.succ_pos n) sz)) ω := by
  have e := (terminal_mixed h sz hK hs g).test hK (grid_meas n T g) (grid_bound n T g)
    (coef_pred ha (midpoint_meas (n+1)) (mesh_pred h (Nat.succ_pos n)))
    (coef_mem ha hξ hg hg' (midpoint_meas (n+1)) (mesh_pred h (Nat.succ_pos n))
      (mesh_mem h (Nat.succ_pos n) sz)) rfl
  filter_upwards [e] with ω hw
  exact (sub_eq_iff_eq_add'.mp hw)

end Unified.Laplace30.DualOrder.Mesh
