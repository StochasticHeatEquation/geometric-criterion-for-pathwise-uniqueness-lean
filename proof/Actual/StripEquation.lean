import Actual.DualPulse
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open Driven PathSpace

def test (w : H T) : Test := (Prod.fst ⁻¹' Ioc 0 (T:ℝ≥0)).indicator
  (fun p => ⟪w,kernel T p.1 p.2⟫)

theorem test_good (w : H T) : Mild.Good (test w) := by
  obtain ⟨R,hr,hR⟩ := kernel_bounded T
  refine ⟨(continuous_const.inner (kernel_cont T)).measurable.indicator
    (measurable_fst measurableSet_Ioc),‖w‖*R,fun p => ?_⟩
  unfold test
  by_cases h : p.1 ∈ Ioc 0 (T:ℝ≥0)
  · rw [indicator_of_mem (mem_preimage.mpr h)]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hR _ _) (norm_nonneg _))
  · simp [h,mul_nonneg (norm_nonneg w) hr]

theorem test_within (w : H T) : Within (T+1) (test w) := by
  intro z hz
  apply indicator_of_notMem
  exact fun (h : z.1 ∈ Ioc 0 (T:ℝ≥0)) => hz ⟨h.1,h.2.trans_lt (by push_cast; simp)⟩

theorem source_inner {ν : Measure Point} [SFinite ν] {b : Point → ℝ}
    (hw : Measurable b) (hi : Integrable (activeValue b 1 T) ν) (w : H T) :
    (∫ z : Plane, Limit.density (source hw hi) z.1 z.2 * w z ∂Clock.spaceTime T) =
      finiteRead ν b (test w) := by
  rw [(pulse_inner (source hw hi) w).2]
  apply integral_congr_ae
  filter_upwards with i
  by_cases hz : i.1 ∈ Ioc 0 (T:ℝ≥0) <;> simp [test,source,activeValue,block,hz]

theorem strip_ae (T : ℕ) : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) ((T:ℝ≥0):ℝ) :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

def X (T : ℕ) (v : Paths.Field Ω) (ω : Ω) : H T := ((path v ω).val T).2

theorem X_meas [F.IsComplete P] (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) : Measurable (X T v) :=
  (coord_cont T).snd.measurable.comp (path_meas hv hr)

theorem X_ae (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) :
    ∀ᵐ ω ∂P, (X T v ω : Plane → ℝ) =ᵐ[Clock.spaceTime T] value (slices v ω) := by
  filter_upwards [represent_box coords hr hv T] with ω hw
  filter_upwards [PathSpace.next (path v ω) T,hw] with z hz he
  exact hz.trans (congrArg NNReal.toReal he)

theorem pair_of_shots {ν ν' : Measure Point} [SFinite ν] [SFinite ν'] {g : Point → ℝ}
    (hw : Measurable g) (hi : Integrable (activeValue g 1 T) ν)
    (hi' : Integrable (activeValue g 1 T) ν') (w Y U : H T)
    (he : ∀ᵐ z ∂Clock.spaceTime T, Y z = U z + shot ν g z.1 z.2 - shot ν' g z.1 z.2) :
    ⟪w,Y - U⟫ = finiteRead ν g (test w) - finiteRead ν' g (test w) := by
  rw [L2.inner_def,← source_inner hw hi,← source_inner hw hi',
    ← integral_sub (pulse_inner (source hw hi) w).1 (pulse_inner (source hw hi') w).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub Y U,he,strip_ae T] with z hsub hz ht
  simp only [Real.inner_apply,hsub,Pi.sub_apply,hz,source_heat _ _ ht.2]
  ring

variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)

omit [IsProbabilityMeasure P] [F.IsComplete P] in
include hg in
theorem pair_of_mild {N : Ω → Measure Point} {ν : Measure Point} {v : Paths.Field Ω}
    (hp : Paths.PredictableField F.predictable v) (hr : represents P read (path v) v)
    (hN : ∀ᵐ ω ∂P, Boxes k (N ω)) (hν : Boxes k ν)
    (hs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ x,
      (v t ω x : ℝ) = HeatStart.evolve μ (t+1/(k:ℝ)) x +
         shot (N ω) (marked b γ k v ω) t x - shot ν (marked b γ k v ω) t x) (w : H T) :
    ∀ᵐ ω ∂P, ⟪w,X T v ω - deterministic T μ hk⟫ =
      finiteNoise N ν (marked b γ k v) (test w) ω := by
  obtain ⟨hν',hi⟩ := finite_on_boxes b hg.1 hg.2 hp hN hν 1
  filter_upwards [hi,hs,X_ae T hp hr] with ω hw he' he
  obtain ⟨hN',hi'⟩ := hw
  have hm : Measurable (marked b γ k v ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hp).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  refine pair_of_shots hm (hi' T).1 (hi' T).2 w (X T v ω) (deterministic T μ hk) ?_
  filter_upwards [he,deterministic_ae T μ hk,strip_ae T] with z hz hd ht
  have hi0 := he' z.1.toNNReal (Real.toNNReal_pos.mpr ht.1) z.2
  simp only [Real.coe_toNNReal _ ht.1.le] at hi0
  rw [hz,hd]
  exact hi0

theorem stage_pair (w : H T) :
    let u := stage D L μ b hk hg
    ∀ᵐ ω ∂P, ⟪w,X T u ω - deterministic T μ hk⟫ = pre D L b γ u (test w) ω := by
  intro u
  refine pair_of_mild μ b hk hg (N:=Driven.observed D L) (ν:=Limit.select L (intensity δ))
    (stage_pred D L μ b hk hg) (stage_rep D L μ b hk hg)
    (Limit.boxes D L).1 (Limit.boxes D L).2 ?_ w
  filter_upwards [(Limit.boxes D L).1,sparse_history D L] with ω hν hs
  exact fun t ht x => pointwise_stage D L μ b hk hg (ω:=ω) hν (hs t) ht x

end SHEClosed.Actual.Tight
