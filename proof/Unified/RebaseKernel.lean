import Unified.RebaseSpace
import Mathlib.Probability.Kernel.CondDistrib

/-! Event tilting recovers a kernel's conditional identities from marginal identities. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω S E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Set Ω} {Y : Ω → E} {ξ : Ω → S}

private theorem map_kernel_event {Q : Measure Ω}
    (hy : Measurable Y) (hx : Measurable ξ) (K : Kernel S E)
    (h : Q.map Y = (Q.map ξ).bind K) {A : Set E} (ha : MeasurableSet A) :
    Q (Y ⁻¹' A) = ∫⁻ ω, K (ξ ω) A ∂Q := by
  rw [← Measure.map_apply hy ha,h,Measure.bind_apply ha K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe ha) hx]

theorem reweight_kernel (hy : Measurable Y) (hx : Measurable ξ)
    (K : Kernel S E) [IsMarkovKernel K]
    (h : P.map Y = (P.map ξ).bind K)
    (hr : (reweight P B).map Y = ((reweight P B).map ξ).bind K) :
    (P.restrict B).map Y = ((P.restrict B).map ξ).bind K := by
  ext A ha
  rw [Measure.map_apply hy ha,Measure.bind_apply ha K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe ha) hx]
  have he := map_kernel_event hy hx K hr ha
  rw [reweight_apply,reweight,lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,
    ← map_kernel_event hy hx K h ha] at he
  have hf : 1 + P B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,measure_ne_top P B⟩
  exact (ENNReal.add_right_inj (measure_ne_top P _)).mp
    ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr (by simp))).mp he)

/-- The conditional event identity for an arbitrary sub-σ-algebra. -/
theorem reweight_kernel_past {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → E} {ξ : Ω → S} (hg : g ≤ m)
    (hy : Measurable[m] Y) (hx : Measurable[g] ξ) (K : Kernel S E) [IsMarkovKernel K]
    (h : P.map Y = (P.map ξ).bind K)
    (hr : ∀ B : Set Ω, MeasurableSet[g] B →
      (reweight (m:=m) P B).map Y = ((reweight (m:=m) P B).map ξ).bind K) :
    ∀ B : Set Ω, MeasurableSet[g] B → ∀ A : Set E, MeasurableSet A →
      P (B ∩ Y ⁻¹' A) = ∫⁻ ω in B, K (ξ ω) A ∂P := by
  intro B hB A ha
  have hm := hx.mono hg le_rfl
  have he := map_kernel_event hy hm K (reweight_kernel hy hm K h (hr B hB)) ha
  rwa [Measure.restrict_apply (hy ha),inter_comm] at he

variable {ZSpace : Type*} [MeasurableSpace ZSpace] {Z : Ω → ZSpace} {f : ZSpace → S}

/-- Joint law when the initial state can be read from a past observation. -/
theorem reweight_kernel_joint (hy : Measurable Y) (hz : Measurable Z)
    (hf : Measurable f) (K : Kernel S E) [IsMarkovKernel K]
    (h : P.map Y = (P.map (f ∘ Z)).bind K)
    (hr : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Z inferInstance] B →
      (reweight P B).map Y = ((reweight P B).map (f ∘ Z)).bind K) :
    P.map (fun ω => (Z ω,Y ω)) = P.map Z ⊗ₘ K.comap f hf := by
  apply Measure.ext_prod
  intro B A hb ha
  rw [Measure.map_apply (hz.prodMk hy) (hb.prod ha),Measure.compProd_apply_prod hb ha,
    setLIntegral_map hb ((K.comap f hf).measurable_coe ha) hz]
  have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
    measurable_iff_comap_le.mpr le_rfl
  exact reweight_kernel_past hz.comap_le hy (hf.comp hm) K h hr _ (hm hb) _ ha

/-- Conditional distribution version for standard Borel outputs. -/
theorem reweight_kernel_condDistrib [StandardBorelSpace E] [Nonempty E]
    (hy : Measurable Y) (hz : Measurable Z) (hf : Measurable f)
    (K : Kernel S E) [IsMarkovKernel K]
    (h : P.map Y = (P.map (f ∘ Z)).bind K)
    (hr : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Z inferInstance] B →
      (reweight P B).map Y = ((reweight P B).map (f ∘ Z)).bind K) :
    condDistrib Y Z P =ᵐ[P.map Z] K.comap f hf :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hz hy
    (reweight_kernel_joint hy hz hf K h hr)

end Unified.Shift
