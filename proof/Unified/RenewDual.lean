import Unified.MildSpaceTime
import Unified.RenewPaths

/-! Duality for paths with a random finite initial measure. The initial heat
pairing is bounded separately on each path. The averaging steps require
neither an initial mass moment nor densities at prescribed positive times. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Shift
open Unified.Mild Unified.Paths Unified.Gaussian Unified.HeatStart Unified.MildKernel
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {J : Test → Ω → ℝ} {r : ℝ}

theorem RandomPaths.current_density (h : RandomPaths P F α ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal ω : Measure ℝ) = densityMeasure (u s.toNNReal ω) := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hy hu
  filter_upwards [ae_restrict_of_ae (current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem RandomPaths.current_pair (h : RandomPaths P F α ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ) := by
  filter_upwards [h.current_density T] with ω hω
  filter_upwards [hω] with s hs
  intro f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold Gaussian.pair
  rw [hs,densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]

theorem random_smoothed (op : Operator P X T J)
    (h : RandomPaths P F α ξ X u) (hrT : (T:ℝ) < r) (y : ℝ) :
    ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve (ξ ω) r y +
      J (onTime T (MildKernel.φ r y)) ω := by
  obtain ⟨C,hC⟩ := regular hrT y
  obtain ⟨k,hk,hj⟩ := (operator_limit hrT y op).exists_seq_tendsto_ae
  filter_upwards [h.cadlag,h.initial,hj,ae_all_iff.mpr fun R => op.dynamic (hC R) h.cadlag] with ω hy h0 hw he
  have hl := (pair_cut_tendsto hrT y (X T ω) (time_mem le_rfl)).comp hk.tendsto_atTop
  have hr := ((pair_cut_tendsto hrT y (X 0 ω) (time_mem (show (0:ℝ≥0) ≤ T from bot_le))).add
    (rate_zero hrT y hy (fun R => (he R).1))).comp hk.tendsto_atTop
  have hh := tendsto_nhds_unique hl ((hr.add hw).congr' (Eventually.of_forall
    (fun n => (he (k n)).2.symm)))
  rw [add_zero,h0,NNReal.coe_zero] at hh
  simpa only [pair,MildKernel.φ,sub_zero,evolve] using hh

theorem random_smoothed_average (op : Operator P X T J)
    (h : RandomPaths P F α ξ X u) (hrT : (T:ℝ) < r) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) (heat f (r - T)) = pair (ξ ω) (heat f r) + J (backward T r f) ω := by
  let M := fun y ω => evolve (X T ω) (r-T) y - evolve (ξ ω) r y
  have hr := T.val_nonneg.trans_lt hrT
  have ht := sub_pos.mpr hrT
  have he (y) : M y =ᵐ[P] J (onTime T (φ r y)) := by
    filter_upwards [random_smoothed op h hrT y] with ω hw
    exact sub_eq_of_eq_add' hw
  have ha (ω : Ω) : Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B := by
    obtain ⟨hm,B,hB⟩ := evolve_bounded (X T ω) ht
    obtain ⟨hn,C,hC⟩ := evolve_bounded (ξ ω) hr
    exact ⟨hm.sub hn,B+C,fun y => (norm_sub_le ..).trans (add_le_add (hB y) (hC y))⟩
  obtain ⟨⟨C,hC⟩,hk⟩ := kernel_family hrT
  have hw := op.average hf (fun y => (good_onTime hrT y).1) hC hk he (ae_of_all _ ha)
  rw [backward_eq hrT]
  filter_upwards [hw] with ω hω
  have hi' (ν : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
      Integrable (fun y => evolve ν t y * f y) :=
    (HeatStart.integrable ν ht).mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [hω]
  simp only [M,sub_mul]
  rw [integral_sub (hi' _ ht) (hi' _ hr),pair_heat _ f ht,pair_heat _ f hr]
  ring

theorem random_terminal (op : Operator P X T J)
    (h : RandomPaths P F α ξ X u) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) f = pair (ξ ω) (heat f T) + J (backward T T f) ω := by
  let R := fun n : ℕ => (T:ℝ) + 1/((n:ℝ)+1)
  have hR : Tendsto R atTop (𝓝 (T:ℝ)) := by
    simpa [R] using (tendsto_const_nhds (x := (T:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n) : (T:ℝ) < R n := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  have hl := op.limit (fun n => (backward_good T (R n) f).1)
    (fun n => backward_bound T (R n) f) (backward_good T T f)
    (fun z => ((backward_tendsto T f z).tendsto _).comp hR)
  obtain ⟨k,hk,hj⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr (fun n => random_smoothed_average op h (hh n) f hf),hj]
    with ω he hw
  have ha := (pair_heat_cont (X T ω) f).tendsto _ |>.comp
    ((hR.comp hk.tendsto_atTop).sub (tendsto_const_nhds (x := (T:ℝ))))
  have hb := (((pair_heat_cont (ξ ω) f).tendsto _).comp (hR.comp hk.tendsto_atTop)).add hw
  have hy := tendsto_nhds_unique ha (hb.congr' (Eventually.of_forall (fun n => (he (k n)).symm)))
  simpa only [sub_self,show heat f 0 = f from funext (heat_zero f)] using hy

theorem random_spacetime (op : Operator P X T J)
    (h : RandomPaths P F α ξ X u) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ => pair (X s.toNNReal ω) (G.slice s)) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, pair (X s.toNNReal ω) (G.slice s)) =
        pair (ξ ω) (G.start T) + J (G.potential T) ω := by
  let M := fun (s : ℝ) ω => pair (X s.toNNReal ω) (G.slice s) - pair (ξ ω) (G.initial s)
  have hm (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) : M s =ᵐ[P] J (G.kernel s) := by
    have hp := op.restrict (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    filter_upwards [random_terminal hp h _ (G.slice_integrable s)] with ω hw
    rw [Real.coe_toNNReal _ hs.1.le] at hw
    exact sub_eq_iff_eq_add'.mpr hw
  have hb (ω : Ω) (s : ℝ) := Clock.pairing_bound (G.initial_bound s) (ξ ω)
  have ha : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => M r ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖M s ω‖ ≤ B := by
    filter_upwards [h.cadlag] with ω hw
    obtain ⟨B,hB⟩ := G.path_bound hw T
    exact ⟨fun s _ => (G.path_right hw s).sub (G.initial_pair_cont (ξ ω)).continuousWithinAt,
      B + G.B * ↑(ξ ω).mass,fun s hs => (norm_sub_le _ _).trans (add_le_add (hB s hs) (hb ω s))⟩
  obtain ⟨hg,he⟩ := op.time_average (fun s _ => (backward_good _ _ _).1)
    (fun s _ z => (backward_bound _ _ _ z).trans (G.slice_bound s)) G.kernel_right hm ha
  refine ⟨hg,?_⟩
  filter_upwards [h.cadlag,he] with ω hw hx
  obtain ⟨B,hB⟩ := G.path_bound hw T
  have h1 := integrableOn_of_right_bounded (fun s _ => G.path_right hw s) hB
  have h2 := integrableOn_of_right_bounded (T := T)
    (fun _ _ => (G.initial_pair_cont (ξ ω)).continuousWithinAt) (fun s _ => hb ω s)
  refine ⟨h1,?_⟩
  change J (G.potential T) ω = ∫ s in Ioc (0:ℝ) T, M s ω at hx
  unfold M at hx
  rw [integral_sub h1 h2,G.start_eq] at hx
  rw [hx,add_sub_cancel]

theorem random_duality
    (op : Operator P X T J) (h : RandomPaths P F α ξ X u) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair (ξ ω) (G.start T) + J (G.potential T) ω := by
  obtain ⟨hg,he⟩ := random_spacetime op h G
  refine ⟨hg,?_⟩
  filter_upwards [he,h.current_pair T] with ω hw hp
  have hh : G.observe u ω =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun s => pair (X s.toNNReal ω) (G.slice s) := hp.mono fun s hs => (hs (G.slice s)).symm
  exact ⟨hw.1.congr_fun_ae hh.symm, (integral_congr_ae hh).trans hw.2⟩

end Unified.Shift
