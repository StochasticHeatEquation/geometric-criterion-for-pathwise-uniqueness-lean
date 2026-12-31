import DotL11Split
import Unified.MildSpaceTime

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

open TopologicalSpace

omit [IsProbabilityMeasure P] in
/-- The right endpoint is among the countably many deterministic reads. -/
theorem all_times {Y Z : ℝ≥0 → Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, ∀ r < T, ContinuousWithinAt (fun u => Y u ω) (Ioi r) r)
    (hz : ∀ᵐ ω ∂P, ∀ r < T, ContinuousWithinAt (fun u => Z u ω) (Ioi r) r)
    (he : ∀ r ≤ T, Y r =ᵐ[P] Z r) :
    ∀ᵐ ω ∂P, ∀ r ≤ T, Y r ω = Z r ω := by
  filter_upwards [hy,hz,he T le_rfl,
    ae_all_iff.mpr (fun n => he (min (denseSeq ℝ≥0 n) T) (min_le_right ..))]
    with ω hY hZ hT hω r hr
  rcases hr.eq_or_lt with rfl | h
  · exact hT
  apply tendsto_nhds_unique_of_frequently_eq (hY r h) (hZ r h)
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu h))
  have hx := hω n
  rw [min_eq_left (hn.2.trans_le (min_le_right ..)).le] at hx
  exact ⟨_,hsub ⟨hn.1,hn.2.trans_le (min_le_left ..)⟩,hx⟩

theorem rate_right {g : ℝ → ℝ} (hi : IntegrableOn g (Ioc (0:ℝ) T)) (ht : t < T) :
    ContinuousWithinAt (fun u : ℝ≥0 => ∫ z in Ioc (0:ℝ) u, g z) (Ioi t) t := by
  have h : IntegrableOn g (Icc (0:ℝ) T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  apply (intervalIntegral.continuousOn_primitive h (t:ℝ) (Mild.time_mem ht.le)).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto t).mono_left
    nhdsWithin_le_nhds,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr
  exact Mild.time_mem (show r < T from hr).le

theorem test_right (h : Mild.Regular T φ ψ C) {Y : Clock.Trajectory}
    (hy : IsCadlag Y) (ht : t < T) :
    ContinuousWithinAt (fun r : ℝ≥0 => pair (Y r) (φ r)) (Ioi t) t := by
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    (h.test _ (Mild.time_mem ht.le)).1.continuous
    (fun y => (h.bound _ (Mild.time_mem ht.le) y).1) (hy.isRightContinuous t).tendsto
  obtain ⟨L,hL⟩ := Clock.below_some_level hy T
  have hh : Tendsto (fun r : ℝ≥0 => C * L * ((r:ℝ)-t)) (𝓝[>] t) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      (((NNReal.continuous_coe.tendsto t).sub_const (t:ℝ)).const_mul (C*L)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi t))
  have hdiff : Tendsto (fun r : ℝ≥0 => pair (Y r) (φ r) - pair (Y r) (φ t))
      (𝓝[>] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr hu
    have htr : t ≤ r := (show t < r from hr).le
    have hrt : r ≤ T := (show r < T from hu).le
    rw [← (h.ftc (Y r) htr hrt).2]
    refine (norm_setIntegral_le_of_norm_le_const (C:=C*L) measure_Ioc_lt_top ?_).trans_eq ?_
    · intro z hz
      have hz' : z ∈ Icc (0:ℝ) T :=
        ⟨(NNReal.coe_nonneg _).trans hz.1.le,hz.2.trans (NNReal.coe_le_coe.mpr hrt)⟩
      exact (Clock.pairing_bound (fun x => (h.bound z hz' x).2.1) _).trans
        (mul_le_mul_of_nonneg_left (hL r ⟨bot_le,hrt⟩).le h.pos)
    rw [Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr htr)]
  simpa only [sub_add_cancel,zero_add,pair,ContinuousWithinAt] using hdiff.add hp

theorem regular_restrict (h : Mild.Regular T φ ψ C) (ht : t ≤ T) : Mild.Regular t φ ψ C := by
  have hs : Icc (0:ℝ) (t:ℝ) ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht
  have hw : Mild.strip t ⊆ Mild.strip T := Set.prod_mono hs Subset.rfl
  exact ⟨h.pos,fun r hr => h.test r (hs hr),fun r hr => h.time r (hs hr),
    h.lap.mono hw,h.dt.mono hw,fun r hr => h.bound r (hs hr)⟩

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
