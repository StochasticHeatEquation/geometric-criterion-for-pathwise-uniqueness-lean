import Unified.DotTakeover.G04Laplace.G04GridLimitsR5
import Unified.DotTakeover.G04Laplace.G04GridDualPointR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid
open Smooth

theorem heat_peak_antitone {h δ : ℝ} (hh : 0 < h) (hd : h ≤ δ) :
    heatKernel δ 0 ≤ heatKernel h 0 := by
  rw [heatKernel,heatKernel,if_pos (hh.trans_le hd),if_pos hh]
  simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
  exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))

theorem finite_mass_eq (ν : FiniteMeasure ℝ) : mass ν = (ν.mass:ℝ) := by
  rw [mass,Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem smooth_mass_bound (ν : FiniteMeasure ℝ) {h δ L : ℝ} (hh : 0 < h) (hd : h ≤ δ)
    (hL : mass ν ≤ L) (x : ℝ) :
    HeatStart.evolve ν δ x ∈ Icc (0:ℝ) (heatKernel h 0*L) := by
  refine ⟨HeatStart.nonneg _ _ _,?_⟩
  have h := heat_bound ν (hh.trans_le hd) x
  rw [Real.norm_of_nonneg (HeatStart.nonneg _ _ _),← finite_mass_eq] at h
  exact h.trans (mul_le_mul (heat_peak_antitone hh hd) hL (by rw [finite_mass_eq]; positivity) (heatKernel_nonneg _ _))

theorem power_profile_integrable {f : ℝ → ℝ} {α K : ℝ} (hα : 1 ≤ α) (hK : 0 ≤ K)
    (hf : Integrable f) (hmeas : Measurable f) (hbound : ∀ x, f x ∈ Icc 0 K) :
    Integrable (fun x => (f x)^α) ∧
    (∫ x, (f x)^α) ≤ K^(α-1)*(∫ x, f x) := by
  have hle (x : ℝ) : (f x)^α ≤ K^(α-1)*f x := by
    have hx := hbound x
    by_cases hz : f x = 0
    · simp [hz,Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le hα))]
    · have hp : 0 < f x := lt_of_le_of_ne hx.1 (Ne.symm hz)
      calc
        _ = (f x)^(α-1)*(f x)^(1:ℝ) := by rw [← Real.rpow_add hp]; congr 1; ring
        _ = (f x)^(α-1)*f x := by rw [Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hα)) hx.1
  have hi : Integrable (fun x => (f x)^α) := by
    apply (hf.const_mul (K^(α-1))).mono' (hmeas.pow_const _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hbound x).1 _)]
    exact hle x
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hf.const_mul _) hle

theorem smooth_power_mass_bound (ν : FiniteMeasure ℝ) {h δ L α : ℝ} (hh : 0 < h) (hd : h ≤ δ)
    (hL : 0 ≤ L) (hcap : mass ν ≤ L) (hα : 1 ≤ α) :
    Integrable (fun x => (HeatStart.evolve ν δ x)^α) ∧
    (∫ x, (HeatStart.evolve ν δ x)^α) ≤ (heatKernel h 0*L)^(α-1)*L := by
  have hd0 := hh.trans_le hd
  have hm : Measurable (HeatStart.evolve ν δ) :=
    Absorption.joint_heat.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hp := power_profile_integrable hα (mul_nonneg (heatKernel_nonneg _ _) hL)
    (HeatStart.integrable ν hd0) hm (smooth_mass_bound ν hh hd hcap)
  refine ⟨hp.1,hp.2.trans ?_⟩
  rw [HeatStart.mass ν hd0]
  exact mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg (mul_nonneg (heatKernel_nonneg _ _) hL) _)

variable {E : Type} {V : Paths.Process E} {σ : E → WithTop ℝ≥0} {T : ℝ≥0}

theorem mesh_alive_of_live {s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) {ζ : E}
    (hlive : (s:WithTop ℝ≥0) ≤ σ ζ) (n : ℕ) :
    ζ ∈ aliveEvent σ (meshLeft T s n) :=
  (WithTop.coe_lt_coe.mpr (meshIndex_cell hT hs n).2.1).trans_le hlive

theorem mesh_eventually_dead {s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) {ζ : E}
    (hdead : σ ζ < (s:WithTop ℝ≥0)) :
    ∀ᶠ n in atTop, ζ ∉ aliveEvent σ (meshLeft T s n) := by
  cases he : σ ζ with
  | top => rw [he] at hdead; exact (not_lt_of_ge le_top hdead).elim
  | coe t =>
    rw [he] at hdead
    have ht : t < s := WithTop.coe_lt_coe.mp hdead
    have hmesh := (tendsto_nhdsWithin_iff.mp (mesh_left_tendsto hT hs)).1
    filter_upwards [hmesh.eventually (Ioi_mem_nhds ht)] with n hn
    intro h
    change (meshLeft T s n:WithTop ℝ≥0) < σ ζ at h
    rw [he] at h
    exact (not_lt_of_ge hn.le) (WithTop.coe_lt_coe.mp h)

theorem live_endTime {s : ℝ≥0} (hs : s ≤ T) (ζ : E) (hlive : (s:WithTop ℝ≥0) ≤ σ ζ) :
    s ≤ endTime T σ ζ := by
  apply WithTop.coe_le_coe.mp
  rw [coe_end]
  exact le_min (WithTop.coe_le_coe.mpr hs) hlive

end G04.Dual.Grid
#print axioms G04.Dual.Grid.heat_peak_antitone
#print axioms G04.Dual.Grid.smooth_mass_bound
#print axioms G04.Dual.Grid.power_profile_integrable
#print axioms G04.Dual.Grid.smooth_power_mass_bound
#print axioms G04.Dual.Grid.mesh_alive_of_live
#print axioms G04.Dual.Grid.mesh_eventually_dead
#print axioms G04.Dual.Grid.live_endTime
