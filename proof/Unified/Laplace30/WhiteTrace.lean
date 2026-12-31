import Unified.Laplace30.OrderSites
import Unified.Laplace30.WhiteProbes
import Unified.Laplace30.HeatTraceL1
import Unified.Laplace30.RowSelect
import Unified.Local16.CoefficientGenerator14
import Unified.MildSmoothed
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Local16 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Gaussian Shift.Endpoint
universe u
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T γ δ : ℝ} {b : Strong.Fixed 2}
    {μ : State} {N : Paths.Process Ω} {v : Paths.Field Ω}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem density_slices (h : Paths.WeakData P F 2 μ N v) :
    ∀ᵐ s : ℝ ∂volume, 0 < s → ∀ᵐ ω ∂P,
      Tendsto (fun k => ∫⁻ x, ‖evolve (N s.toNNReal ω) (lag k) x -
        realField v s.toNNReal ω x‖ₑ) atTop (𝓝 0) := by
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.leftDensity)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp ha] with s hs
  intro hs'
  filter_upwards [hs hs',h.gaussian rfl] with ω hy hc
  have hd : (N s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) := by
    have he : (fun t => N t ω).leftLim s.toNNReal = N s.toNNReal ω :=
      (hc.continuousWithinAt (s := Set.Iic s.toNNReal)).leftLim_eq
    rw [← he]
    exact hy
  have hm : Measurable (v s.toNNReal ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := h.predictable
    exact hv.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  exact density_trace hm hd

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem trace_selected (T : ℝ) (h : Paths.WeakData P F 2 μ N v) (r : ℕ → ℕ) (hr : StrictMono r) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ TraceAlong P T N v (r ∘ q) := by
  obtain ⟨Y,hy,he⟩ := Shift.path_version (P := P)
    (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  let U (k : ℕ) (z : ℝ × Ω × ℝ) := evolve (Y z.1.toNNReal z.2.1) (lag (r k)) z.2.2 -
    frame T (realField v) z
  have hm (k : ℕ) : Measurable (U k) := by
    have hh : Measurable (fun p : FiniteMeasure ℝ × ℝ × ℝ => evolve p.1 p.2.1 p.2.2) :=
      Absorption.joint_heat
    exact (hh.comp ((hy.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      measurable_snd.fst)).prodMk (measurable_const.prodMk measurable_snd.snd))).sub
      (window_pred T (real_pred h.predictable)).measurable_zeroExtend
  let Q := (volume.restrict (Ioo 0 T)).prod P
  let V (n : ℕ) (p : (ℝ × Ω) × ℝ) := U n (p.1.1,p.1.2,p.2)
  have mv (n : ℕ) : Measurable (V n) := (hm n).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hl : ∀ᵐ p ∂Q, Tendsto (fun n => ∫⁻ x, ‖V n (p,x)‖ₑ) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto _
      (fun k => (mv k).eNorm.lintegral_prod_right'))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (density_slices h)]
      with t ht ht'
    filter_upwards [he,ht' ht.1] with ω he' hw
    simp only [V,U,frame_value,ite_eq_left ht,← he']
    exact hw.comp hr.tendsto_atTop
  obtain ⟨q,hq,hh⟩ := select_l1_rows mv hl
  have ha := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hh)
  refine ⟨q,hq,?_⟩
  let S := {z : ℝ × Ω × ℝ | z.1 ∉ Ioo 0 T} ∪
    {z | Tendsto (fun k => U (q k) z) atTop (𝓝 0)}
  have hs : MeasurableSet S := (measurableSet_Ioo.preimage measurable_fst).compl.union
    (measurableSet_tendsto _ (fun k => hm (q k)))
  have hc : ∀ᵐ z ∂planeNoise P, z ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp ha] with t ht
    apply (Measure.ae_prod_iff_ae_ae (hs.preimage measurable_prodMk_left)).mpr
    by_cases hi : t ∈ Ioo 0 T
    · filter_upwards [ht hi] with ω hω
      filter_upwards [hω] with x hx
      exact Or.inr hx
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ => Or.inl hi
  filter_upwards [Measure.ae_ae_of_ae_prod ((scatter_preserves P).quasiMeasurePreserving.ae hc)]
    with p hp
  intro ht
  filter_upwards [hp,he] with ω hw hω
  rw [hω]
  exact tendsto_sub_nhds_zero_iff.mp (hw.resolve_left (fun h => h ht.1))

end Unified.Laplace30.WhiteGrid
