import Unified.Theory12.NativeEnergy
import Unified.RenewDensity

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

open Shift.Endpoint HeatStart

theorem trace_on_slices (h : Paths.PathData P F 2 μ N v) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ᵐ ω ∂P, ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun k => evolve (N t.toNNReal ω) (lag k) x) atTop
        (𝓝 (realField v t.toNNReal ω x)) := by
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.leftDensity)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp ha] with s hs
  intro hs'
  obtain ⟨w,_,hw⟩ := h.fixed _ (Real.toNNReal_pos.mpr hs')
  filter_upwards [hs hs',h.gaussian rfl,hw] with ω hy hc hw'
  have hd : (N s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) := by
    have he : (fun t => N t ω).leftLim s.toNNReal = N s.toNNReal ω :=
      (hc.continuousWithinAt (s := Set.Iic s.toNNReal)).leftLim_eq
    rw [← he]
    exact hy
  have hm : Measurable (v s.toNNReal ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := h.predictable
    exact hv.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  have he : (fun x => (w ω x : ℝ≥0∞)) =ᵐ[volume] (fun x => (v s.toNNReal ω x : ℝ≥0∞)) :=
    (withDensity_eq_iff_of_sigmaFinite hw'.1.measurable.coe_nnreal_ennreal.aemeasurable
      hm.coe_nnreal_ennreal.aemeasurable).mp (hw'.2.symm.trans hd)
  filter_upwards [he] with x hx
  have hh : w ω x = v s.toNNReal ω x := ENNReal.coe_injective hx
  rw [realField,← hh]
  exact Regular.heat_trace hw'.1 hw'.2 x

theorem trace_rows (T : ℝ) (h : Paths.PathData P F 2 μ N v) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ slab T → ∀ᵐ ω ∂P,
      Tendsto (fun k => evolve (N p.1.toNNReal ω) (lag k) p.2) atTop
        (𝓝 (row (frame T (realField v)) p ω)) := by
  obtain ⟨Y,hy,he⟩ := Shift.path_version (P := P)
    (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  let U (k : ℕ) (z : ℝ × Ω × ℝ) := evolve (Y z.1.toNNReal z.2.1) (lag k) z.2.2 -
    frame T (realField v) z
  have hm (k : ℕ) : Measurable (U k) := by
    have hh : Measurable (fun p : FiniteMeasure ℝ × ℝ × ℝ => evolve p.1 p.2.1 p.2.2) :=
      Absorption.joint_heat
    exact (hh.comp ((hy.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      measurable_snd.fst)).prodMk (measurable_const.prodMk measurable_snd.snd))).sub
      (window_pred T (real_pred h.predictable)).measurable_zeroExtend
  let S := {z : ℝ × Ω × ℝ | z.1 ∉ Set.Ioo 0 T} ∪ {z | Tendsto (fun k => U k z) atTop (𝓝 0)}
  have hs : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).compl.union (measurableSet_tendsto _ hm)
  have hh : ∀ᵐ z ∂planeNoise P, z ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [trace_on_slices h] with t ht
    apply (Measure.ae_prod_iff_ae_ae (hs.preimage measurable_prodMk_left)).mpr
    by_cases ha : t ∈ Set.Ioo 0 T
    · filter_upwards [he,ht ha.1] with ω he' hw
      filter_upwards [hw] with x hx
      right
      simp only [Set.mem_ofPred_eq,U,frame_value,ite_eq_left ha,← he',tendsto_sub_nhds_zero_iff]
      exact hx
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ => Or.inl ha
  filter_upwards [Measure.ae_ae_of_ae_prod ((scatter_preserves P).quasiMeasurePreserving.ae hh)]
    with p hp
  intro ht
  filter_upwards [hp,he] with ω hw hω
  rw [hω]
  exact tendsto_sub_nhds_zero_iff.mp (hw.resolve_left (fun h => h ht.1))

end Unified.Theory12
