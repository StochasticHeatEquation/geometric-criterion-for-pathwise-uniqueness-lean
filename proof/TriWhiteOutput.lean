import TriWhiteRows
import TriHeatMild

/-! The vector output is read from past probes on the full physical slab. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
namespace SHEUnified.TriHeat.White
open Unified
open Unified.Theory12
open Unified.Theory12.DC30
open Unified.Local20.DC30 (probe probe_eq mean patch patch_before probe_meas probe_limit mean_rows)
open Unified.Local20.Past (Plane)
set_option maxHeartbeats 1400000
open Unified.Group16Stop
open Unified.Couple.Lip (slice)
open Unified.LinearInputs16 (cost cost_lower)
open Unified.Theory10 (Multiplier freeHeat drive)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}
    {c f : ScalarField Ω} {S : ℝ≥0} {η K : ℝ} {D : Set ℝ}
    {ν : FiniteMeasure ℝ}

omit m in
theorem mild_zero (N : ℝ≥0 → Ω → Conv.Space) (ω : Ω) (p : Plane) :
    mildValue S ν 0 f N ω p = Conv.init S ν p + N S ω p := by
  simp [mildValue,value,drift,scalar,slice]

theorem output {N : ℝ≥0 → Ω → Conv.Space} (hf : PredictableField F f)
    (hn : Measurable (N S))
    (hx : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S] mildValue S ν 0 (c * f) N ω) :
    ∀ᵐ p ∂volume, p ∈ slab S →
      ∀ᵐ ω ∂P, Tendsto (fun n => ⟪probe n p,N S ω⟫_ℝ) atTop
        (𝓝 (row (frame S f) p ω - lineStart ν p)) := by
  let U (z : Ω × Plane) := row (frame S f) z.2 z.1 - Conv.init S ν z.2
  have hu : Measurable U :=
    ((window_pred S hf).measurable_zeroExtend.comp
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).sub
        ((Lp.stronglyMeasurable (Conv.init S ν)).measurable.comp measurable_snd)
  let d (n : ℕ) (z : Ω × Plane) := dist ⟪probe n z.2,N S z.1⟫_ℝ (U z)
  have hd (n) : Measurable (d n) :=
    ((show Continuous (fun w : Conv.Space × Conv.Space => ⟪w.1,w.2⟫_ℝ) by fun_prop).measurable.comp
      (((probe_meas n).comp measurable_snd).prodMk (hn.comp measurable_fst))).dist hu
  have hm : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  have : SFinite (Clock.spaceTime S) := by rw [clock_slab]; infer_instance
  have hl : ∀ᵐ z ∂P.prod (Clock.spaceTime S), Tendsto (fun n => d n z) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto _ hd)).mpr
    filter_upwards [hx] with ω hw
    rw [clock_slab] at hw ⊢
    filter_upwards [hw,ae_restrict_mem hm,ae_restrict_of_ae (probe_limit (N S ω))]
      with p hp ht hy
    have he : U (ω,p) = N S ω p := by
      change frame S f (p.1,ω,p.2) - Conv.init S ν p = _
      rw [frame_slice f ω p ht,hp,mild_zero,add_sub_cancel_left]
    simp only [d,he]
    exact tendsto_iff_dist_tendsto_zero.mp hy
  have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
  have h' := h.and (Conv.init_ae S ν)
  rw [clock_slab] at h'
  filter_upwards [(ae_restrict_iff' hm).mp h'] with p hp
  intro ht
  obtain ⟨hq,he⟩ := hp ht
  filter_upwards [hq] with ω hw
  change Conv.init S ν p = lineStart ν p at he
  rw [← he]
  exact tendsto_iff_dist_tendsto_zero.mpr hw

end SHEUnified.TriHeat.White
end
#check @SHEUnified.TriHeat.White.mild_zero
#print axioms SHEUnified.TriHeat.White.mild_zero
#check @SHEUnified.TriHeat.White.output
#print axioms SHEUnified.TriHeat.White.output
