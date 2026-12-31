import Unified.HolderSmall
import Unified.HolderForcing

/-! The centered point values keep the heat term separate at the initial trace. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [F.IsComplete P]

omit [IsProbabilityMeasure Q] in
theorem center_fatou {V : ℕ → Ω → ℝ} {v : Ω → ℝ} (q : ℝ)
    (hm : ∀ k, Measurable (V k))
    (hl : ∀ᵐ ω ∂Q, Tendsto (fun k => V k ω) atTop (𝓝 (v ω))) :
    (∫⁻ ω, ENNReal.ofReal |v ω| ^ q ∂Q) ≤
    liminf (fun k => ∫⁻ ω, ENNReal.ofReal |V k ω| ^ q ∂Q) atTop := by
  have h' (k) : Measurable (fun ω => ENNReal.ofReal |V k ω| ^ q) :=
    (continuous_abs.measurable.comp (hm k)).ennreal_ofReal.pow_const _
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le h')
  filter_upwards [hl] with ω hw
  exact (Tendsto.liminf_eq ((ENNReal.continuous_rpow_const (y:=q)).continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw.abs))).symm.le

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem center_trace (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hQ : Q ≪ P) (hT : 0 < T) (x q : ℝ) (τ : Ω → WithTop ℝ≥0) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal
      |(recoveredProfile (X T ω) x : ℝ) - evolve (ξ ω) T x| ^ q ∂Q) ≤
    liminf (fun k => ∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |evolve (X T ω) (lag k) x - evolve (ξ ω) ((T:ℝ)+lag k) x| ^ q ∂Q) atTop := by
  have ht := NNReal.coe_pos.mpr hT
  refine center_fatou (Q:=Q.restrict {ω | (T : WithTop ℝ≥0) ≤ τ ω})
    (V:=fun k ω => evolve (X T ω) (lag k) x - evolve (ξ ω) ((T:ℝ)+lag k) x)
    (v:=fun ω => (recoveredProfile (X T ω) x : ℝ) - evolve (ξ ω) T x) q (fun k =>
    (measurable_evolve ((h.adapted T).mono (F.le _) le_rfl) (lag_mem k).1 x).sub
      (measurable_evolve (h.initial_measurable.mono (F.le 0) le_rfl)
        (add_pos ht (lag_mem k).1) x)) ?_
  filter_upwards [ae_restrict_of_ae (hQ.ae_le (hf.reading h.adapted hT).2)] with ω hw
  have h0 : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun k => ((T:ℝ)+lag k,x)) atTop (𝓝 ((T:ℝ),x)) := by
    simpa using ((h0.const_add (T:ℝ)).prodMk_nhds (tendsto_const_nhds (x:=x)))
  have he : Tendsto (fun k => evolve (ξ ω) ((T:ℝ)+lag k) x) atTop
      (𝓝 (evolve (ξ ω) T x)) := by
    simpa only [Function.comp_def] using ((HeatStart.joint_continuous (ξ ω) ht x).tendsto.comp hl)
  exact (heat_trace (μ:=X T ω) (v:=recoveredProfile (X T ω))
    (recoveredProfile (X T ω)).continuous hw x).sub he

omit [IsProbabilityMeasure Q] in
theorem kernel_to_cut (Q : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (j : ℝ) {p : ℝ × ℝ} (ht : p.1 ≤ (D:ℝ)) :
    conv (kernel a) (source Q τ u j D) p =
      conv (cut ((D:ℝ)+2) a) (source Q τ u j D) p := by
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ)
  · rw [cut_eq (show (p-z).1 ≤ (D:ℝ)+2 by
      simp only [Prod.fst_sub]; linarith [show 0 < z.1 from hz.1])]
  simp only [source,indicator_of_notMem hz,mul_zero]

theorem centered_source (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hQ : Q ≪ P) (ha : 1 ≤ a) (ha2 : a ≤ 2) (hC : C < ∞)
    (hi : (∫⁻ p, source Q τ u j D p) < ∞) (hτ : IsStoppingTime F τ)
    (hv : ValueBound Q τ ξ X u D a j q C) :
    ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (D:ℝ) →
      (∫⁻ ω in {ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω},
        ENNReal.ofReal |(u p.1.toNNReal ω p.2 : ℝ) - evolve (ξ ω) p.1 p.2| ^ q ∂Q)
      ≤ C * (1 + conv (cut ((D:ℝ)+2) a) (source Q τ u j D) p) := by
  have hs : TypicalDelay P X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      hf _ (Real.toNNReal_pos.mpr ht)
  let G := source Q τ u j D
  have hm : Measurable G := source_measurable h.predictable hτ _ _
  filter_upwards [trace_profile h hs,
    conv_lag (L:=(D:ℝ)+2) (by positivity) ha ha2 hm hi] with p hp hl ht
  have hT := Real.toNNReal_pos.mpr ht.1
  have hT' := Real.toNNReal_le_iff_le_coe.mpr ht.2
  let L := fun k => conv (backwardCut ((D:ℝ)+2) a) G (p+(lag k,0))
  have hmono : Monotone (fun y : ℝ≥0∞ => C * (1+y)) :=
    fun _ _ h => mul_le_mul_right (add_le_add le_rfl h) _
  have hc : Continuous (fun y : ℝ≥0∞ => C * (1+y)) :=
    (ENNReal.continuous_const_mul hC.ne).comp (continuous_const_add (1:ℝ≥0∞))
  rw [← kernel_to_cut Q τ u j ht.2]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((center_trace h hf hQ hT p.2 q τ).trans ?_)
  · filter_upwards [ae_restrict_of_ae (hQ.ae_le (hp ht.1))] with ω hw
    rw [hw.2,Real.coe_toNNReal _ ht.1.le]
  refine le_trans ?_ (hmono hl)
  refine le_trans ?_ (hmono.map_liminf_of_continuousAt (F:=atTop) L hc.continuousAt).symm.le
  refine liminf_le_liminf ?_
  filter_upwards with k
  refine (hv _ hT' _ (lag_mem k) p.2).trans (hmono ?_)
  have hk := smooth_clock (P:=Q) (τ:=τ) (u:=u) (j:=j) hT' (lag_mem k) a p.2
  rw [Real.coe_toNNReal _ ht.1.le,Prod.mk.eta] at hk
  exact hk
end Unified.Regular
