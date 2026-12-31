import Unified.Theory12.GridAbsorb

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P] [IsFiniteMeasure μ]

theorem stopped_grid_rows (rule : GridStopRule W) (hn : 0 < n)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : LocalCell W μ T ξ γ X) (k : ℕ) :
    gridBound n P μ T ξ γ (stopField (energyStop (cellField X) k) (cellField X)) := by
  let u := cellField X
  have hu := field_pred (local_pred h) hn
  let τ := energyStop u k
  let v := stopField τ u
  have ht := hu.isStoppingTime_energyStop k
  have hv := hu.stopField ht
  have hi := frame_stop_L2 (P := P) T hu k
  filter_upwards [frame_sections hi hv] with p hm
  by_cases hs : p ∈ slab T
  · obtain ⟨Y,hy,ha⟩ := stopped_variation rule hn hξ hg hg' h ht hi hs
    let U (ω : Ω) := Y ω + startValue n μ p.1 p.2
    have he : Reads W (fun ω => U ω - startValue n μ p.1 p.2)
        (fun z => gridImpulse n T z.1 z.2.2 p * burn T ξ γ v z) :=
      reads_congr hy (ae_of_all _ fun _ => add_sub_cancel_right _ _) EventuallyEq.rfl
    rw [gridStart_eq n μ hs]
    refine reads_upper he ?_ hm
    filter_upwards [ha] with ω hw
    change row (frame T v) p ω ^ 2 ≤ U ω ^ 2
    by_cases hh : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω
    · have hd : row (frame T v) p ω = row (frame T u) p ω := by
        simp only [row,frame_value,ite_eq_left hs.1,v,stopField]
        exact ite_eq_left ⟨Real.toNNReal_pos.mpr hs.1.1,hh⟩
      rw [hd,show U ω = row (frame T u) p ω from (eq_sub_iff_add_eq.mp (hw hh).symm)]
    · have hd : row (frame T v) p ω = 0 := by
        simp only [row,frame_value,ite_eq_left hs.1,v,stopField]
        exact ite_eq_right (fun hx => hh hx.2)
      rw [hd,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
  · have hz : row (frame T v) p = 0 := funext fun ω =>
      frame_confined T v (p.1,ω,p.2) fun hh => hs ⟨hh,Set.mem_univ _⟩
    change (∫ ω, row (frame T v) p ω ^ 2 ∂P) ≤ _
    simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

/-- The a priori moment follows from the *local* equation. No cell read
or integrability of the unstopped stochastic integral is needed. -/
theorem local_grid_energy (rule : GridStopRule W) (hn : 0 < n)
    (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : LocalCell W μ T ξ γ X) :
    MemLp (frame T (cellField X)) 2 (planeNoise P) := by
  let u := cellField X
  have hu := field_pred (local_pred h) hn
  have hi := field_local (P := P) hu hn h.cont
  have hh := ((dampCost_limit hT).const_mul 2).mul_const (lipSq ξ γ)
  rw [mul_zero,zero_mul] at hh
  obtain ⟨η,hη,hm⟩ := ((eventually_ge_atTop 0).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hb (k : ℕ) : (∫ z, frame T (stopField (energyStop u k) u) z ^ 2 ∂planeNoise P) ≤
      (4 * ∫ p, gridStart n μ T p ^ 2) / weight η T := by
    have hh' := absorb_grid hn hT hξ hg hg' hη hm (hu.stopField (hu.isStoppingTime_energyStop k))
      (frame_stop_L2 T hu k) (stopped_grid_rows rule hn hξ hg hg' h k)
    simpa only [energy,weight,zero_mul,neg_zero,Real.exp_zero,one_mul] using hh'
  apply (memLp_two_iff_integrable_sq (window_pred T hu).measurable_zeroExtend.aestronglyMeasurable).mpr
  exact (fatou_bound (fun k => (frame_stop_L2 T hu k).integrable_sq)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _) (stopped_converges T hu hi)
    tendsto_const_nhds (Eventually.of_forall hb)).1

end Unified.Theory12
