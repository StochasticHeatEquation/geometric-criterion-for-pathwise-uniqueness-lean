import L08Weak.CMFieldCore

/-! No separate clock requirement. The unit slab has finite L¹ mass by
the càdlàg bound, and square integrability controls the upper tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}
open DotCMCompact.SignedMild Unified.Mild Unified.Gaussian Unified.Stable
open scoped BoundedContinuousFunction
variable {q γ a : ℝ} {S : Kernel Ω Source.Z} {X : Paths.Process Ω} {u : Paths.Field Ω}

structure FieldEvidence (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  adapted : Adapted F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  square : ∀ᵐ ω ∂P, MemLp (realD (realField u) ω) 2 (slab 0 1)

theorem field_first (d : FieldEvidence P F a γ X u H) :
    ∀ᵐ ω ∂P, (∫⁻ z, Clock.power u 1 ω z ∂slab 0 1) ≠ ∞ := by
  filter_upwards [d.cadlag,Measure.ae_ae_of_ae_prod d.left] with ω hx hu
  obtain ⟨L,hL⟩ := Clock.below_some_level hx 1
  rw [slab_eq,lintegral_prod _ (Clock.measurable_power d.pred 1 ω).aemeasurable]
  have he : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      (∫⁻ y, Clock.power u 1 ω (s,y)) ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hu] with s hs hs'
    have hmass := hL.left_mass hx (Real.toNNReal_pos.mpr hs.1)
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    change ((Function.leftLim (fun t => X t ω) s.toNNReal : FiniteMeasure ℝ) : Measure ℝ) =
      Paths.densityMeasure (u s.toNNReal ω) at hs'
    rw [hs',Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hmass
    simpa only [Clock.power,ENNReal.rpow_one] using hmass
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (lintegral_mono_ae he)

theorem field_second (d : FieldEvidence P F a γ X u H) :
    ∀ᵐ ω ∂P, (∫⁻ z, Clock.power u 2 ω z ∂slab 0 1) ≠ ∞ := by
  filter_upwards [d.square] with ω hω
  have h := (hω.integrable_norm_pow (by norm_num)).hasFiniteIntegral
  unfold HasFiniteIntegral at h
  refine ne_top_of_le_ne_top h.ne (lintegral_mono fun z => ?_)
  simp [Clock.power,realD,realField,ENNReal.rpow_ofNat,Real.norm_eq_abs,
    Real.eNorm_eq_ofReal_abs,abs_of_nonneg]

theorem field_clock (ha : 0 < a) (hg : 0 ≤ γ) (hj : 1 ≤ a*γ) (hj' : a*γ ≤ 2)
    (d : FieldEvidence P F a γ X u H) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 H ω ≠ ∞ := by
  filter_upwards [field_first d,field_second d,d.amplitude] with ω h₁ h₂ h
  have hf := ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  rw [← lintegral_add_left (Clock.measurable_power d.pred 1 ω),slab_eq,
    lintegral_prod (fun z => Clock.power u 1 ω z + Clock.power u 2 ω z) ((Clock.measurable_power d.pred 1 ω).add
      (Clock.measurable_power d.pred 2 ω)).aemeasurable] at hf
  refine ne_top_of_le_ne_top hf ?_
  apply lintegral_mono_ae
  filter_upwards [h] with s hs
  apply lintegral_mono_ae
  filter_upwards [hs] with y hy
  let x := (u s.toNNReal ω y : ℝ≥0∞)
  have he : ‖H s.toNNReal ω y‖ₑ ≤ x^γ := by
    rw [Real.eNorm_eq_ofReal_abs,show x = ENNReal.ofReal (u s.toNNReal ω y : ℝ) from
      ENNReal.ofReal_coe_nnreal.symm, ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg]
    exact ENNReal.ofReal_le_ofReal hy
  apply (ENNReal.rpow_le_rpow he ha.le).trans
  rw [← ENNReal.rpow_mul,mul_comm γ a]
  change x ^ (a * γ) ≤ x ^ (1:ℝ) + x ^ (2:ℝ)
  rcases le_total x 1 with hx|hx
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx hj).trans le_self_add
  exact (ENNReal.rpow_le_rpow_of_exponent_le hx hj').trans le_add_self

theorem field_core (ha : 0 < a) (hg : 0 ≤ γ) (hj : 1 ≤ a*γ) (hj' : a*γ ≤ 2)
    (d : FieldEvidence P F a γ X u H) : FieldCore P F a γ X u H :=
  ⟨d.adapted,d.cadlag,d.zero,d.pred,d.left,d.amplitude,d.coeff,
    field_clock ha hg hj hj' d,d.square⟩

end DotCM.Mix
#check @DotCM.Mix.field_first
#print axioms DotCM.Mix.field_first
#check @DotCM.Mix.field_second
#print axioms DotCM.Mix.field_second
#check @DotCM.Mix.field_clock
#print axioms DotCM.Mix.field_clock
#check @DotCM.Mix.field_core
#print axioms DotCM.Mix.field_core
