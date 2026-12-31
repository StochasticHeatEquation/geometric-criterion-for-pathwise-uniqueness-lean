import L38L11Stopped
import Unified.MildSpaceTime

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization 2}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State} {f q : ℕ → Shape} {C : ℝ}


open Unified.Mild Unified.Gaussian Unified.Clock Topology TopologicalSpace

theorem restrict_test {t : ℝ≥0} {φ ψ : Mild.Family} (h : Regular T φ ψ C)
    (ht : t ≤ T) : Regular t φ ψ C := by
  have A : Icc (0:ℝ) (t:ℝ) ⊆ Icc (0:ℝ) (T:ℝ) :=
    Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr ht)
  have B : strip t ⊆ strip T := fun _ hz => ⟨A hz.1,hz.2⟩
  exact ⟨h.pos,fun s hs => h.test s (A hs),fun s hs => h.time s (A hs),
    h.lap.mono B,h.dt.mono B,fun s hs => h.bound s (A hs)⟩

theorem restrict_good {t : ℝ≥0} {φ : Mild.Family} (h : Mild.Good (onTime T φ))
    (ht : t ≤ T) : Mild.Good (onTime t φ) := by
  let A : Set (ℝ≥0 × ℝ) := Prod.fst ⁻¹' Iic t
  have e : onTime t φ = A.indicator (onTime T φ) := by
    funext z
    exact RegularizedBounds.onTime_cut ht φ z.1 z.2
  rw [e]
  obtain ⟨hm,B,hB⟩ := h
  refine ⟨hm.indicator (measurable_fst measurableSet_Iic),max B 0,fun z => ?_⟩
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact (hB z).trans (le_max_left ..)
  · rw [indicator_of_notMem hz,norm_zero]
    exact le_max_right ..

/-- The derivative bound in Regular controls variation of the test on each path. -/
theorem read_right {t : ℝ≥0} {f p : Mild.Family} (h : Regular T f p C) {Y : Trajectory}
    (hy : IsCadlag Y) (ht : t < T) :
    Tendsto (fun r : ℝ≥0 => pair (Y r) (f r)) (𝓝[>] t) (𝓝 (pair (Y t) (f t))) := by
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    (h.test _ (time_mem ht.le)).1.continuous (fun x => (h.bound _ (time_mem ht.le) x).1)
      (hy.isRightContinuous t)
  have hm := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
    (hy.isRightContinuous t)
  have hd := (((NNReal.continuous_coe.continuousWithinAt (s := Ioi t) (x := t)).tendsto).sub
    (tendsto_const_nhds (x := (t:ℝ)))).norm
  rw [sub_self,norm_zero] at hd
  have hk := (hd.const_mul C).mul hm
  rw [mul_zero,zero_mul] at hk
  have hz : Tendsto (fun r : ℝ≥0 => pair (Y r) (f r) - pair (Y r) (f t)) (𝓝[>] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr
    have hi (s : ℝ≥0) (hs : s ≤ T) : Integrable (f s) (Y r : Measure ℝ) :=
      (integrable_const C).mono' (h.test _ (time_mem hs)).1.continuous.aestronglyMeasurable
        (ae_of_all _ (fun x => (h.bound _ (time_mem hs) x).1))
    unfold pair
    rw [← integral_sub (hi r hr.le) (hi t ht.le)]
    exact pairing_bound (g := fun x => f r x - f t x)
      (fun x => (convex_Icc (0:ℝ) (T:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => f s x) (f' := fun s => p s x)
        (fun s hs => (h.time s hs x).hasDerivWithinAt)
        (fun s hs => (h.bound s hs x).2.1) (time_mem ht.le) (time_mem hr.le)) _
  simpa only [pair,sub_add_cancel,zero_add] using hz.add hp

/-- One event carries the moving-test identity for all times, hence also at
    the cut of the physical field. Here the noise is the genuine Walsh integral. -/
theorem evolution (sol : SchemePath (.white W) r.scheme γ μ X a)
    {f p : Mild.Family} (h : Regular T f p C) (hg : Mild.Good (onTime T f)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      pair (X t ω) (f t) = pair μ (f 0) +
        (∫ s in Ioc (0:ℝ) t, rate (fun v => X v ω) f p s) +
        Real.sqrt 2 * localIntegral W
          (Gaussian.predictable_integrand (root sol).predictable 1 hg.1)
          ((root sol).testLocal hg) t ω := by
  have hc := (scheme_data sol).cadlag
  have hi := (scheme_data sol).initial
  let H := Gaussian.predictable_integrand (root sol).predictable 1 hg.1
  let L := (root sol).testLocal hg
  let I := fun t ω => Real.sqrt 2 * localIntegral W H L t ω
  have hr (ω : Ω) (s : ℝ≥0) :
      Tendsto (fun r => I r ω) (𝓝[>] s) (𝓝 (I s ω)) :=
    (continuous_const.mul ((localIntegral_spec W H L).1.1 ω)).continuousWithinAt
  let d := fun ω => rate (fun s => X s ω) f p
  obtain ⟨M,op,hM⟩ := (root sol).operator T
  have he (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, IntegrableOn (d ω) (Ioc (0:ℝ) t) ∧
      pair (X t ω) (f t) = pair μ (f 0) + (∫ s in Ioc (0:ℝ) t, d ω s) + I t ω := by
    obtain ⟨q,k,heq⟩ := hM _ (restrict_good hg ht)
    have hall : M (onTime t f) =ᵐ[P] I t :=
      heq.trans (RegularizedBounds.white_read W ht H L q k)
    filter_upwards [hi,hall,(op.restrict ht).dynamic (restrict_test h ht) hc] with ω h0 he' hw
    exact ⟨hw.1,by rw [hw.2,h0,he']⟩
  filter_upwards [hc,he T le_rfl,ae_all_iff.mpr fun n =>
    he (min (denseSeq ℝ≥0 n) T) (min_le_right ..)] with ω hy hT hd
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact hT.2
  have hp := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hT.1)
  have hm : Tendsto (fun r : ℝ≥0 => (r:ℝ)) (𝓝[>] t) (𝓝[Icc 0 (T:ℝ)] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with r hr
    exact time_mem hr.le
  have hv := ((hp _ (time_mem hlt.le)).tendsto.comp hm).const_add (pair μ (f 0))
  apply tendsto_nhds_unique_of_frequently_eq (read_right h hy hlt) (hv.add (hr ω t))
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu hlt))
  have heq := (hd n).2
  rw [min_eq_left (lt_min_iff.mp hn.2).2.le] at heq
  exact ⟨_,hsub ⟨hn.1,(lt_min_iff.mp hn.2).1⟩,heq⟩
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
