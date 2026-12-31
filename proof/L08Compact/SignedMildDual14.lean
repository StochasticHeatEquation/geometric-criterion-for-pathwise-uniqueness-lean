import L08Compact.SignedMildMesh14
import Unified.MildSmoothed
import Unified.MildDual
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.MildKernel Unified.HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X Y : Paths.Process Ω} {J : Test → Ω → ℝ} {r : ℝ}

theorem SignedOperator.restrict (op : SignedOperator P X Y T J) {t : ℝ≥0} (ht : t ≤ T) :
    SignedOperator P X Y t J where
  toLinear := op.toLinear
  weak := fun h h' => op.weak h (h'.trans ht)

theorem SignedOperator.smoothed (op : SignedOperator P X Y T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) (h : (T:ℝ) < r) (y : ℝ) :
    ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y - evolve (Y T ω) (r - T) y =
      J (onTime T (MildKernel.φ r y)) ω := by
  obtain ⟨C,hC⟩ := regular h y
  obtain ⟨k,hk,hj⟩ := (op.limit (B := C) (fun R => by
    have he : onTime T (cut R r y) = fun z => Unified.Clock.test R z.2 * onTime T (MildKernel.φ r y) z := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T <;> simp [onTime,cut,hz]
    rw [he]
    exact ((Unified.Clock.test_smooth R).1.continuous.measurable.comp measurable_snd).mul (good_onTime h y).1)
    (fun R z => by
      unfold onTime
      by_cases hz : z.1 ∈ Ioc 0 T
      · rw [indicator_of_mem hz]
        exact ((hC R).bound _ (time_mem hz.2) _).1
      · simpa [hz] using (hC R).pos)
    (good_onTime h y) (onTime_cut_tendsto T r y)).exists_seq_tendsto_ae
  filter_upwards [hc,hc',hi,hj,ae_all_iff.mpr fun R => op.dynamic (hC R) hc hc']
    with ω hy hy' h0 hw he
  have hl := ((pair_cut_tendsto h y (X T ω) (time_mem le_rfl)).sub
    (pair_cut_tendsto h y (Y T ω) (time_mem le_rfl))).comp hk.tendsto_atTop
  have hr := ((((pair_cut_tendsto h y (X 0 ω) (time_mem (show (0:ℝ≥0) ≤ T from bot_le))).sub
    (pair_cut_tendsto h y (Y 0 ω) (time_mem (show (0:ℝ≥0) ≤ T from bot_le)))).add
    (rate_zero h y hy (fun R => (he R).1))).sub
    (rate_zero h y hy' (fun R => (he R).2.1))).comp hk.tendsto_atTop
  have hh := tendsto_nhds_unique hl ((hr.add hw).congr' (Eventually.of_forall
    (fun n => (he (k n)).2.2.symm)))
  rw [h0,sub_self,add_zero,sub_zero,zero_add] at hh
  simpa only [pair,MildKernel.φ,evolve] using hh

theorem SignedOperator.smoothed_average (op : SignedOperator P X Y T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) (h : (T:ℝ) < r) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) (heat f (r - T)) - pair (Y T ω) (heat f (r - T)) =
      J (backward T r f) ω := by
  let M := fun y ω => evolve (X T ω) (r-T) y - evolve (Y T ω) (r-T) y
  have ht := sub_pos.mpr h
  have he (y) : M y =ᵐ[P] J (onTime T (MildKernel.φ r y)) :=
    op.smoothed hc hc' hi h y
  have ha (ω : Ω) : Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B := by
    obtain ⟨hm,B,hB⟩ := evolve_bounded (X T ω) ht
    obtain ⟨hn,C,hC⟩ := evolve_bounded (Y T ω) ht
    exact ⟨hm.sub hn,B+C,fun y => (norm_sub_le ..).trans (add_le_add (hB y) (hC y))⟩
  obtain ⟨⟨C,hC⟩,hk⟩ := kernel_family h
  have hw := op.toLinear.average hf (fun y => (good_onTime h y).1) hC hk he (ae_of_all _ ha)
  rw [backward_eq h]
  filter_upwards [hw] with ω hω
  have hi' (ν : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
      Integrable (fun y => evolve ν t y * f y) :=
    (HeatStart.integrable ν ht).mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [hω]
  simp only [M,sub_mul]
  rw [integral_sub (hi' _ ht) (hi' _ ht),pair_heat _ f ht,pair_heat _ f ht]

theorem SignedOperator.terminal (op : SignedOperator P X Y T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) f - pair (Y T ω) f = J (backward T T f) ω := by
  let R := fun n : ℕ => (T:ℝ) + 1/((n:ℝ)+1)
  have hR : Tendsto R atTop (𝓝 (T:ℝ)) := by
    simpa [R] using (tendsto_const_nhds (x := (T:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n) : (T:ℝ) < R n := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  have hl := op.limit (fun n => (backward_good T (R n) f).1)
    (fun n => backward_bound T (R n) f) (backward_good T T f)
    (fun z => ((backward_tendsto T f z).tendsto _).comp hR)
  obtain ⟨k,hk,hj⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr (fun n => op.smoothed_average hc hc' hi (hh n) f hf),hj]
    with ω he hw
  have ha := (pair_heat_cont (X T ω) f).tendsto _ |>.comp
    ((hR.comp hk.tendsto_atTop).sub (tendsto_const_nhds (x := (T:ℝ))))
  have hb := (pair_heat_cont (Y T ω) f).tendsto _ |>.comp
    ((hR.comp hk.tendsto_atTop).sub (tendsto_const_nhds (x := (T:ℝ))))
  have hy := tendsto_nhds_unique (ha.sub hb) (hw.congr' (Eventually.of_forall (fun n => (he (k n)).symm)))
  simpa only [sub_self,show heat f 0 = f from funext (heat_zero f)] using hy

theorem SignedOperator.spacetime (op : SignedOperator P X Y T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ => pair (X s.toNNReal ω) (G.slice s) -
        pair (Y s.toNNReal ω) (G.slice s)) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, (pair (X s.toNNReal ω) (G.slice s) -
        pair (Y s.toNNReal ω) (G.slice s))) = J (G.potential T) ω := by
  let M := fun (s : ℝ) ω => pair (X s.toNNReal ω) (G.slice s) - pair (Y s.toNNReal ω) (G.slice s)
  have hm (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) : M s =ᵐ[P] J (G.kernel s) := by
    have hp := op.restrict (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    filter_upwards [hp.terminal hc hc' hi _ (G.slice_integrable s)] with ω hw
    rw [Real.coe_toNNReal _ hs.1.le] at hw
    exact hw
  have ha : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => M r ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖M s ω‖ ≤ B := by
    filter_upwards [hc,hc'] with ω hw hw'
    obtain ⟨B,hB⟩ := G.path_bound hw T
    obtain ⟨C,hC⟩ := G.path_bound hw' T
    exact ⟨fun s _ => (G.path_right hw s).sub (G.path_right hw' s),
      B+C,fun s hs => (norm_sub_le _ _).trans (add_le_add (hB s hs) (hC s hs))⟩
  obtain ⟨hg,he⟩ := op.toLinear.time_average (fun s _ => (backward_good _ _ _).1)
    (fun s _ z => (backward_bound _ _ _ z).trans (G.slice_bound s)) G.kernel_right hm ha
  refine ⟨hg,?_⟩
  filter_upwards [ha,he] with ω hw hx
  obtain ⟨B,hB⟩ := hw.2
  exact ⟨integrableOn_of_right_bounded hw.1 hB,hx.symm⟩

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.SignedOperator.spacetime
