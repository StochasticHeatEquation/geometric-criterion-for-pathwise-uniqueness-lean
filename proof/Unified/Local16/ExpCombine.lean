import Unified.Local16.ExpHeat

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

def missSize (c : Control a) (u : Paths.Field Ω) (g : ℝ → ℝ) (p : Ω × ℝ) :=
  ‖∫ y, c.missed u g p.1 p.2 y * (u p.2.toNNReal p.1 y : ℝ)‖ₑ

theorem Profile.miss_meas (h : Profile c d b L g) (hu : Paths.PredictableField F.predictable u) :
    Measurable (c.missSize u g) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hx : Measurable (fun p : (Ω × ℝ) × ℝ => (u p.1.2.toNNReal p.1.1 p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hm.comp (((measurable_real_toNNReal.comp measurable_fst.snd).prodMk
      measurable_fst.fst).prodMk measurable_snd))
  have hd : Measurable (fun p : (Ω × ℝ) × ℝ => c.expDt g p.1.2 p.2) := by
    have ha := c.measurable
    have hg := h.smooth.continuous.measurable
    unfold expDt expTest multiplier phase
    fun_prop
  have he : Measurable (fun p : (Ω × ℝ) × ℝ =>
      c.missed u g p.1.1 p.1.2 p.2 * (u p.1.2.toNNReal p.1.1 p.2 : ℝ)) := by
    unfold missed
    exact (Measurable.ite (measurableSet_lt measurable_const hx) hd measurable_const).mul hx
  exact (he.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.eNorm

theorem Profile.error_le (h : Profile c d b L g) (hu : Paths.PredictableField F.predictable u)
    (X : Paths.Process Ω) (ω : Ω) (T : ℝ≥0) :
    ‖∫ s in Ioc (0:ℝ) T, c.errorRate X u g ω s‖ₑ ≤ c.heatLoss X g T ω + c.heightLoss u g T ω := by
  have hm : Measurable (fun s => c.missSize u g (ω,s)) :=
    (h.miss_meas hu).comp (measurable_prodMk_left (x := ω))
  change _ ≤ c.heatLoss X g T ω + ∫⁻ s in Ioc (0:ℝ) T, c.missSize u g (ω,s)
  rw [heatLoss,← lintegral_add_right _ hm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => eNorm_add_le _ _)

def terminalErr (c : Control a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (g : ℝ → ℝ) (T : ℝ≥0) (ω : Ω) :=
  pair (X T ω) g - pair μ (fun x => Real.exp (c.A x) * g x)

theorem JumpTilt.combine [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, ‖c.terminalErr μ X g T ω‖ₑ ∂Q T) ≤
      (∫⁻ ω, c.heatLoss X g T ω ∂Q T) + (∫⁻ ω, c.heightLoss u g T ω ∂Q T) +
        c.noisePrice d b L m₀ * ENNReal.ofReal T ^ c.noiseExponent := by
  obtain ⟨W,ha,_,_,he,hq⟩ := j.exp_weak sol h (by linarith) hδ
  have hw : Measurable (fun ω => ‖W T ω‖ₑ) := ((ha T).mono (F.le T) le_rfl).eNorm
  have hh : Measurable (c.heightLoss u g T) :=
    (h.miss_meas sol.paths.predictable).lintegral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) T))
  refine le_trans ?_ (add_le_add le_rfl
    (j.noise_error sol h hd hT hδ.le hm (hq 1 le_rfl a.property.1)))
  rw [← lintegral_add_right _ hh,← lintegral_add_right _ hw]
  apply lintegral_mono_ae
  filter_upwards [he] with ω hω
  rw [terminalErr,hω.2]
  exact (eNorm_add_le _ _).trans (add_le_add (h.error_le sol.paths.predictable X ω T) le_rfl)

end Unified.Local16.Control
