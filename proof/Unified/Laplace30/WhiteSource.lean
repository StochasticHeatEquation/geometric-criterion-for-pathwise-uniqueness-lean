import Unified.Laplace30.OrderSites
import Unified.Laplace30.Terminal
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

/-! Use the ordinary weak equation with the actual coefficient.
No fixed-time density version enters the white-noise read. -/
omit m in
theorem amplitude_white (b : Strong.Fixed 2) (hg : 0 ≤ γ) (v : Paths.Field Ω) :
    SHEClosed.Actual.amplitude b.scheme γ v =
      Couple.amp (Couple.shifted Set.univ b.ξ γ) v := by
  funext t ω y
  apply NNReal.coe_injective
  rw [Strong.Fixed.scheme,
    DotCoefficient14.actual_amplitude_eq_shifted _ _ _ _ _ hg,Couple.amp]
  have e := b.full rfl
  rw [e,Real.coe_toNNReal _ (DotCoefficient14.shifted_nonneg_original _ _ b.pos hg
    (NNReal.coe_nonneg _))]

open Couple Conv in
theorem gaussian_energy (h : ClockRoot.WhiteEquation W b.scheme γ μ N v) :
    LocallySquareIntegrable P (realField v) := by
  intro s
  obtain ⟨M,_,hm⟩ := Conv.RootPath.white_mild h s
  filter_upwards [hm] with ω hw
  have he : MemLp (Lip.slice (realField v) ω) 2 (Clock.spaceTime s) := by
    rw [spaceTime_eq]
    refine (hw.2.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    simp only [Conv.field,Set.indicator_of_mem hp]
    rfl
  have hf := he.eLpNorm_lt_top
  rw [Lip.norm_energy (real_pred h.choose.predictable)] at hf
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hf
  exact lt_irrefl _ hf


theorem smoothed_source (hg : 0 ≤ γ)
    (h : ClockRoot.WhiteEquation W b.scheme γ μ N v) (s : ℝ≥0) {r : ℝ}
    (hr : (s:ℝ) < r) (y : ℝ) :
    ∃ (p : PredictableField F (Gaussian.integrand 1
        (Couple.amp (Couple.shifted univ b.ξ γ) v) (Mild.onTime s (MildKernel.φ r y))))
      (l : LocallySquareIntegrable P (Gaussian.integrand 1
        (Couple.amp (Couple.shifted univ b.ξ γ) v) (Mild.onTime s (MildKernel.φ r y)))),
      ∀ᵐ ω ∂P, evolve (N s ω) (r-s) y = evolve μ r y +
        Real.sqrt 2 * localIntegral W p l s ω := by
  have q := Gaussian.root_input W h
  rw [amplitude_white b hg] at q
  obtain ⟨J,op,hJ⟩ := q.operator s
  obtain ⟨p,l,e⟩ := hJ _ (MildKernel.good_onTime hr y)
  refine ⟨p,l,?_⟩
  filter_upwards [e,op.smoothed h.choose.cadlag h.choose.initial hr y] with ω he hω
  exact hω.trans (congrArg (evolve μ r y + ·) he)

variable {p : ℝ × ℝ} {τ : Ω → WithTop ℝ≥0}
theorem smooth_read_weak (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ClockRoot.WhiteEquation W b.scheme γ μ N v)
    (hp : p ∈ slab T) (hd : 0 < δ) (hr : p.1 + δ < T)
    (ht : IsStoppingTime F τ)
    (hi : MemLp (smoothRay δ T b.ξ γ (stopField τ (realField v)) p) 2 (planeNoise P)) :
    ∃ Y, Reads W Y (smoothRay δ T b.ξ γ (stopField τ (realField v)) p) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
        evolve (N p.1.toNNReal ω) δ p.2 - evolve μ (p.1+δ) p.2 = Y ω := by
  have hξ := b.pos
  have hh : (p.1.toNNReal : ℝ) < p.1+δ := by rw [Real.coe_toNNReal _ hp.1.1.le]; linarith
  obtain ⟨hH,hL,he⟩ := smoothed_source hg h p.1.toNNReal hh p.2
  let G := zeroExtendField (sourceField b.ξ γ v p δ)
  have ha : (fun z => Real.sqrt 2 * clip τ G z) =ᵐ[planeNoise P]
      smoothRay δ T b.ξ γ (stopField τ (realField v)) p := by
    rw [← clip_smooth]
    have hz : ∀ᵐ z ∂planeNoise P, z.1 ≠ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ p.1 by simp [ae_iff])
    filter_upwards [hz] with z hz
    unfold clip
    split
    · exact source_value hξ hg hg' hp hd hr v z hz
    · exact mul_zero _
  have hj : MemLp (clip τ G) 2 (planeNoise P) := by
    apply (hi.const_mul (Real.sqrt 2)⁻¹).ae_eq
    filter_upwards [ha] with z hz
    rw [← hz,inv_mul_cancel_left₀ (by positivity)]
  have hl : LocalRead W p.1.toNNReal (localIntegral W hH hL p.1.toNNReal) G :=
    ⟨_,hH,hL,EventuallyEq.rfl,EventuallyEq.rfl⟩
  obtain ⟨Y,hy,hw⟩ := clip_read hl (source_causal _ _ _ _ _) ht hj
  refine ⟨_,reads_congr (reads_scale (Real.sqrt 2) hy) EventuallyEq.rfl ha.symm,?_⟩
  filter_upwards [he,hw] with ω hω hy'
  intro hc'
  rw [Real.coe_toNNReal _ hp.1.1.le,add_sub_cancel_left] at hω
  rw [hω,hy' hc',add_sub_cancel_left]

end Unified.Laplace30.WhiteGrid
