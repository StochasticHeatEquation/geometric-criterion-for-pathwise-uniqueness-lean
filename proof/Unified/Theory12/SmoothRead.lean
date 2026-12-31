import Unified.Theory12.NativeEnergy
import Unified.Theory12.HeatShift

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

variable [F.IsRightContinuous] [F.IsComplete P]

open Couple HeatStart

variable {δ : ℝ} {p : ℝ × ℝ} {τ : Ω → WithTop ℝ≥0}

def smoothRay (δ T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ × Ω × ℝ) :=
  laterImpulse δ T z.1 z.2.2 p * burn T ξ γ u z

def sourceField (ξ γ : ℝ) (v : Paths.Field Ω) (p : ℝ × ℝ) (δ : ℝ) :=
  Gaussian.integrand 1 (amp (shifted Set.univ ξ γ) v)
    (Mild.onTime p.1.toNNReal (MildKernel.φ (p.1+δ) p.2))

omit m in
theorem source_causal (ξ γ : ℝ) (v : Paths.Field Ω) (p : ℝ × ℝ) (δ : ℝ) :
    causal p.1.toNNReal (zeroExtendField (sourceField ξ γ v p δ)) := by
  intro z hz
  simp [zeroExtendField,sourceField,Gaussian.integrand,Mild.onTime,hz]

omit m in
theorem clip_smooth (τ : Ω → WithTop ℝ≥0) (δ T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) :
    clip τ (smoothRay δ T ξ γ u p) = smoothRay δ T ξ γ (stopField τ u) p := by
  ext z
  simp only [clip,smoothRay,burn,frame_value,stopField]
  split_ifs <;> simp [sigma0_zero]

omit m in
theorem source_value (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hp : p ∈ slab T)
    (hd : 0 < δ) (hr : p.1 + δ < T) (v : Paths.Field Ω)
    (z : ℝ × Ω × ℝ) (hz : z.1 ≠ p.1) :
    Real.sqrt 2 * zeroExtendField (sourceField ξ γ v p δ) z =
      smoothRay δ T ξ γ (realField v) p z := by
  have hn := (Lip.shifted_coeff MeasurableSet.univ hξ hg hg').nonneg
  by_cases ht : 0 < z.1 ∧ z.1 < p.1
  · have hm : z.1.toNNReal ∈ Set.Ioc 0 p.1.toNNReal :=
      ⟨Real.toNNReal_pos.mpr ht.1,Real.toNNReal_mono ht.2.le⟩
    have hh : p.1+δ-z.1 ∈ Set.Ioo 0 T := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hu : z.1 ∈ Set.Ioo 0 T := ⟨ht.1,ht.2.trans hp.1.2⟩
    simp only [zeroExtendField,ite_eq_left ht.1.le,sourceField,Gaussian.integrand,Mild.onTime,
      Set.indicator_of_mem hm,MildKernel.φ,Real.coe_toNNReal _ ht.1.le,Real.rpow_one,amp,
      Real.coe_toNNReal _ (hn _ _),smoothRay,later_value,
      ite_eq_left ht.2,ite_eq_left hh,burn,frame_value,ite_eq_left hu,sigma0,realField]
    simp only [shifted,Set.indicator_univ]
    ring
  · have hs : z.1.toNNReal ∉ Set.Ioc 0 p.1.toNNReal := by
      intro h
      have ha := Real.toNNReal_pos.mp h.1
      have hb := NNReal.coe_le_coe.mpr h.2
      rw [Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ hp.1.1.le] at hb
      exact ht ⟨ha,lt_of_le_of_ne hb hz⟩
    rw [source_causal ξ γ v p δ z hs,mul_zero,smoothRay,later_value]
    by_cases he : z.1 < p.1
    · rw [burn_confined T ξ γ _ z (fun h => ht ⟨h.1,he⟩),mul_zero]
    · rw [ite_eq_right he,zero_mul]

theorem smooth_read (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ N v)
    (hp : p ∈ slab T) (hd : 0 < δ) (hr : p.1 + δ < T)
    (ht : IsStoppingTime F τ)
    (hi : MemLp (smoothRay δ T ξ γ (stopField τ (realField v)) p) 2 (planeNoise P)) :
    ∃ Y, Reads W Y (smoothRay δ T ξ γ (stopField τ (realField v)) p) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
        evolve (N p.1.toNNReal ω) δ p.2 - evolve μ (p.1+δ) p.2 = Y ω := by
  have hc := Lip.shifted_coeff MeasurableSet.univ hξ hg hg'
  have hh : (p.1.toNNReal : ℝ) < p.1+δ := by rw [Real.coe_toNNReal _ hp.1.1.le]; linarith
  obtain ⟨hH,hL,he⟩ := h.smoothed hc.meas hc.nonneg p.1.toNNReal hh p.2
  let G := zeroExtendField (sourceField ξ γ v p δ)
  have ha : (fun z => Real.sqrt 2 * clip τ G z) =ᵐ[planeNoise P]
      smoothRay δ T ξ γ (stopField τ (realField v)) p := by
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

end Unified.Theory12
