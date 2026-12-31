import Unified.MildSemigroup
import Unified.MildAverage
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
open Unified.HeatStart Unified.MildKernel SheTheorem ProbabilityTheory
open scoped BoundedContinuousFunction
variable {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {r : ℝ}

theorem Operator.smoothed_average (op : Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (h : (T:ℝ) < r) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) (heat f (r - T)) = pair μ (heat f r) + J (backward T r f) ω := by
  let M := fun y ω => evolve (X T ω) (r-T) y - evolve μ r y
  have hr := T.val_nonneg.trans_lt h
  have ht := sub_pos.mpr h
  have he (y) : M y =ᵐ[P] J (onTime T (φ r y)) := by
    filter_upwards [op.smoothed hc hi h y] with ω hw
    exact sub_eq_of_eq_add' hw
  have ha (ω : Ω) : Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B := by
    obtain ⟨hm,B,hB⟩ := evolve_bounded (X T ω) ht
    obtain ⟨hn,C,hC⟩ := evolve_bounded μ hr
    exact ⟨hm.sub hn,B+C,fun y => (norm_sub_le ..).trans (add_le_add (hB y) (hC y))⟩
  obtain ⟨⟨C,hC⟩,hk⟩ := kernel_family h
  have hw := op.average hf (fun y => (good_onTime h y).1) hC hk he (ae_of_all _ ha)
  rw [backward_eq h]
  filter_upwards [hw] with ω hω
  have hi' (ν : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
      Integrable (fun y => evolve ν t y * f y) :=
    (HeatStart.integrable ν ht).mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [hω]
  simp only [M,sub_mul]
  rw [integral_sub (hi' _ ht) (hi' _ hr),pair_heat _ f ht,pair_heat _ f hr]
  ring

theorem Operator.terminal (op : Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) + J (backward T T f) ω := by
  let R := fun n : ℕ => (T:ℝ) + 1/((n:ℝ)+1)
  have hR : Tendsto R atTop (𝓝 (T:ℝ)) := by
    simpa [R] using (tendsto_const_nhds (x := (T:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n) : (T:ℝ) < R n := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  have hl := op.limit (fun n => (backward_good T (R n) f).1)
    (fun n => backward_bound T (R n) f) (backward_good T T f)
    (fun z => ((backward_tendsto T f z).tendsto _).comp hR)
  obtain ⟨k,hk,hj⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr (fun n => op.smoothed_average hc hi (hh n) f hf),hj]
    with ω he hw
  have ha := (pair_heat_cont (X T ω) f).tendsto _ |>.comp
    ((hR.comp hk.tendsto_atTop).sub (tendsto_const_nhds (x := (T:ℝ))))
  have hb := (((pair_heat_cont μ f).tendsto _).comp (hR.comp hk.tendsto_atTop)).add hw
  have hy := tendsto_nhds_unique ha (hb.congr' (Eventually.of_forall (fun n => (he (k n)).symm)))
  simpa only [sub_self,show heat f 0 = f from funext (heat_zero f)] using hy

end Unified.Mild
