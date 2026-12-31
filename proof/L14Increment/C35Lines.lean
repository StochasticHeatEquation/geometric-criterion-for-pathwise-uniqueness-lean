import L14Increment.C35Strong
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

variable {g : Sample} {w : ℕ → Sample} {s : ℕ → ℕ} {T : ℝ≥0}

def LineAE (w : ℕ → Sample) (g : Sample) (T : ℝ≥0) :=
  ∀ᵐ t ∂times T, Tendsto (fun n => ∫ y, |valR (w n) (t,y) - valR g (t,y)|) atTop (𝓝 0)

theorem Strong.line_subseq (h : Strong w g) (T : ℝ≥0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ LineAE (fun k => w (s k)) g T := by
  let D (k : ℕ) (z : PlaneR) := valR (w k) z - valR g z
  have hm (k) : Measurable (D k) := (valR_meas (h.stage k)).sub (valR_meas h.target)
  apply spatial_subseq (P:=times T) (E:=fun n z => D n z.swap)
    (fun n => (hm n).comp measurable_swap)
  refine (h.norm_limit T 1 (Or.inl rfl)).congr' (.of_forall fun n => ?_)
  change eLpNorm (D n) 1 ((times T).prod volume) = _
  rw [eLpNorm_one_eq_lintegral_eNorm (hm n).aestronglyMeasurable,
    lintegral_prod _ (hm n).eNorm.aemeasurable]
  rfl

structure Pass (w : ℕ → Sample) (g : Sample) (T : ℝ≥0) : Prop where
  strong : Strong w g
  point : SpaceAE w g T
  lines : LineAE w g T

theorem Pass.comp (h : Pass w g T) (hs : StrictMono s) :
    Pass (fun n => w (s n)) g T :=
  ⟨h.strong.comp hs,h.point.mono fun _ hz => hz.comp hs.tendsto_atTop,
    h.lines.mono fun _ hz => hz.comp hs.tendsto_atTop⟩

theorem Strong.choose_pass (h : Strong w g) (T : ℝ≥0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Pass (fun n => w (s n)) g T := by
  obtain ⟨u,hu,he⟩ := h.point_subseq T
  obtain ⟨v,hv,hv'⟩ := (h.comp hu).line_subseq T
  exact ⟨u ∘ v,hu.comp hv,(h.comp hu).comp hv,
    he.mono fun _ hz => hz.comp hv.tendsto_atTop,hv'⟩

theorem line_int (h : Valid g) (T : ℝ≥0) :
    ∀ᵐ t ∂times T, Integrable (fun y => valR g (t,y)) :=
  (memLp_one_iff_integrable.mp (one h T)).prod_right_ae

theorem probe_int {u : ℝ → ℝ} (h : Integrable u) (f : ℝ →ᵇ ℝ) :
    Integrable (fun y => u y * f y) :=
  h.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)

theorem probe_limit {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ n, Integrable (u n)) (hv : Integrable v)
    (h : Tendsto (fun n => ∫ y, |u n y - v y|) atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, u n y * f y) atTop (𝓝 (∫ y, v y * f y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := h.mul_const ‖f‖
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← integral_sub (probe_int (hu n) f) (probe_int hv f), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono ((probe_int (hu n) f).sub (probe_int hv f)).norm
    (((hu n).sub hv).abs.mul_const ‖f‖) ?_
  intro y
  change ‖u n y * f y - v y * f y‖ ≤ |u n y - v y| * ‖f‖
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

def heat (g : Sample) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :=
  ∫ y, (g t y : ℝ) * (f.flow (r-t)).f y

theorem Pass.heat_limit (h : Pass w g T) (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ t ∂times T, Tendsto (fun k => heat (w k) f r t.toNNReal)
      atTop (𝓝 (heat g f r t.toNNReal)) := by
  filter_upwards [h.lines,line_int h.strong.target T,
    ae_all_iff.mpr (fun n => line_int (h.strong.stage n) T)] with t ht hi hj
  exact probe_limit hj hi ht (f.flow (r-t.toNNReal)).f

end TimeRead
end SHEUnified.L14Increment
