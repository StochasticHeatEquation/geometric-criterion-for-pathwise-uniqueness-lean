import Unified.Local16.ExpNoise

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

theorem compact_weight (hd : 16 ≤ d) (hs : IsCompact S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x) := by
  let U := Icc (0:ℝ) 1 ×ˢ S
  have hp (p : ℝ × ℝ) (h : p ∈ U) : 0 < d/2-p.1 := by linarith [h.1.2]
  have hw : ContinuousOn (Weighted.w d) U := by
    let f := fun p : ℝ × ℝ => d/2-p.1
    have hf : ContinuousOn f U := by unfold f; fun_prop
    have hu : ContinuousOn (fun p => (Real.sqrt (2*Real.pi*f p))⁻¹ *
        Real.exp (-(p.2^2)/(2*f p))) U :=
      (((continuousOn_const.mul hf).sqrt).inv₀ (fun p h =>
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (hp p h))).ne')).mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_snd.pow 2).neg.div
          (continuousOn_const.mul hf)
          (fun p h => (mul_pos (by norm_num : (0:ℝ) < 2) (hp p h)).ne')))
    exact hu.congr (fun p h => by rw [Weighted.w,heatKernel,ite_eq_left (hp p h)])
  have hi := hw.inv₀ (fun p h => (heatKernel_pos (hp p h) p.2).ne')
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hi
  refine ⟨max 0 B,le_max_left ..,fun t ht x hx => ?_⟩
  have h : 0 < Weighted.w d (t,x) := heatKernel_pos (hp _ ⟨ht,hx⟩) _
  have he := hB (t,x) ⟨ht,hx⟩
  simp only [Pi.inv_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)] at he
  exact (div_le_iff₀ h).mp (by rw [one_div]; exact he.trans (le_max_right _ _))

theorem support_holder (hs : IsCompact S) (hq : 0 < q) (hq' : q < 2)
    {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U) (T : ℝ≥0) :
    (∫⁻ p, U p ^ q * S.indicator (fun _ => (1:ℝ≥0∞)) p.2 ∂Weighted.strip 0 T) ≤
      Weighted.l2 T U ^ q * (ENNReal.ofReal T * volume S) ^ (1-q/2) := by
  have hq₂ : 0 < 2-q := sub_pos.mpr hq'
  have hp : Real.HolderConjugate (2/q) (2/(2-q)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hq).mpr hq',by field_simp; ring⟩
  let V := fun p : ℝ × ℝ => S.indicator (fun _ => (1:ℝ≥0∞)) p.2
  have hv : Measurable V := (measurable_const.indicator hs.measurableSet).comp measurable_snd
  have hV : (∫⁻ p, V p ^ (2/(2-q)) ∂Weighted.strip 0 T) = ENNReal.ofReal T * volume S := by
    have he (p : ℝ × ℝ) : V p ^ (2/(2-q)) = V p := by
      by_cases h : p.2 ∈ S
      · simp [V,h]
      · simp [V,h,ENNReal.zero_rpow_of_pos (by positivity : 0 < 2/(2-q))]
    simp_rw [he]
    rw [Weighted.strip,lintegral_prod _ hv.aemeasurable]
    simp only [V,lintegral_indicator hs.measurableSet,one_mul,lintegral_const,
      Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,mul_comm]
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq (Weighted.strip 0 T) hp
    (hm.pow_const q).aemeasurable hv.aemeasurable).trans_eq
  rw [hV]
  unfold Weighted.l2
  simp_rw [← ENNReal.rpow_mul,show q*(2/q) = 2 by field_simp,
    show 1/(2/q) = 1/2*q by field_simp,show 1/(2/(2-q)) = 1-q/2 by field_simp]

end Unified.Local16.Control
