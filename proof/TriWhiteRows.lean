import TriWhiteGrid
import RayRows

/-! The full-time heat kernel and the given Walsh noise use the same past balls. -/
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

variable {S : ℝ≥0} {T : ℝ}

theorem probe_kernel (n : ℕ) {p : Plane} (hp : p.1 < S) (s : ℝ≥0) (y : ℝ) :
    ⟪probe n p,Conv.atom S s y⟫_ℝ = mean n p (freeImpulse S s y) := by
  rw [probe_eq,mean,mean]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (patch n p) from measurableSet_closedBall),
    ae_restrict_of_ae (Conv.atom_ae S s y)] with q hq he
  have ht := (patch_before n hq).trans hp
  rw [he,free_value]
  by_cases hs : (s:ℝ) < q.1
  · have h : q.1 - s ∈ Ioo (0:ℝ) S := ⟨sub_pos.mpr hs,by linarith [s.coe_nonneg]⟩
    rw [ite_eq_left ⟨hs,ht⟩,ite_eq_left h,← heatKernel_neg _ (y - q.2),neg_sub]
  · rw [ite_eq_right (fun h => hs h.1),
      ite_eq_right (fun h : q.1 - s ∈ Ioo (0:ℝ) S => hs (sub_pos.mp h.1))]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ → ℝ} {C : ℝ × Ω × ℝ → ℝ}

theorem ray_rows (ht : 0 < T) (mc : Measurable C) (pv : PredictableField F V)
    (hi : MemLp (C * frame T V) 2 (planeNoise P)) :
    (∀ n p, MemLp (fun z => mean n p (fun q => lr T C V q z)) 2 (planeNoise P)) ∧
    ∀ᵐ p ∂volume, Tendsto
      (fun n => ∫ z, (mean n p (fun q => lr T C V q z) - lr T C V p z)^2 ∂planeNoise P)
        atTop (𝓝 0) := by
  let K (w : Plane × ℝ × Ω × ℝ) := lr T C V w.1 w.2
  have h := free_rows (T := T) (μ := planeNoise P) (b := C * frame T V)
    (s := Prod.fst) (y := fun z => z.2.2) ht measurable_fst measurable_snd.snd
    (mc.mul (window_pred T pv).measurable_zeroExtend) hi
  have hm := h.1.comp (show Measurable (@Prod.swap Plane (ℝ × Ω × ℝ)) from
    measurable_swap)
  have ho : MeasurePreserving Prod.swap (volume.prod (planeNoise P))
      ((planeNoise P).prod (volume : Measure Plane)) := Measure.measurePreserving_swap
  have hk := ho.integrable_comp_of_integrable h.2
  change Measurable K at hm
  change Integrable (fun w => K w ^ 2) (volume.prod (planeNoise P)) at hk
  exact mean_rows (K := K) (ν := planeNoise P) hm hk

theorem clock_slab (S : ℝ≥0) :
    Clock.spaceTime S = (volume : Measure Plane).restrict (slab S) := by
  rw [slab,Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict,Measure.restrict_univ]

omit m in
theorem frame_slice (f : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (p : Plane) (h : p ∈ slab S) :
    frame S f (p.1,ω,p.2) = Couple.Lip.slice f ω p := by
  simp only [frame_value,ite_eq_left h.1,Couple.Lip.slice]

theorem slab_sign (h : ∀ᵐ z ∂planeNoise P, 0 ≤ frame S V z) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ Couple.Lip.slice V ω z := by
  have hp := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((scatter_preserves P).quasiMeasurePreserving.ae h))
  filter_upwards [hp] with ω hw
  rw [clock_slab]
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem
    (show MeasurableSet (slab S) from measurableSet_Ioo.prod MeasurableSet.univ)] with p hx ht
  change 0 ≤ frame S V (p.1,ω,p.2) at hx
  rwa [frame_slice V ω p ht] at hx

end SHEUnified.TriHeat.White
end
#check @SHEUnified.TriHeat.White.probe_kernel
#print axioms SHEUnified.TriHeat.White.probe_kernel
#check @SHEUnified.TriHeat.White.ray_rows
#print axioms SHEUnified.TriHeat.White.ray_rows
#check @SHEUnified.TriHeat.White.clock_slab
#print axioms SHEUnified.TriHeat.White.clock_slab
#check @SHEUnified.TriHeat.White.frame_slice
#print axioms SHEUnified.TriHeat.White.frame_slice
#check @SHEUnified.TriHeat.White.slab_sign
#print axioms SHEUnified.TriHeat.White.slab_sign
