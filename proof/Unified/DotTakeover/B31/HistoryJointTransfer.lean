import Mathlib.Probability.HasCondDistrib

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SHEUnified.Group11.Fibre.Decode
variable {Ω B T : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → T} {L : Ω → B}

theorem joint_event_transfer (hY : Measurable Y) (hL : Measurable L)
    (K : Kernel B T) [IsMarkovKernel K] (hK : HasCondDistrib Y L K P)
    {E : Set T} (hE : MeasurableSet E) (h : ∀ᵐ ω ∂P, Y ω ∈ E) :
    ∀ᵐ b ∂P.map L, ∀ᵐ z ∂K b, z ∈ E := by
  have hS : MeasurableSet (Prod.snd ⁻¹' Eᶜ : Set (B × T)) :=
    hE.compl.preimage measurable_snd
  have he := congrArg (fun μ : Measure (B × T) => μ (Prod.snd ⁻¹' Eᶜ)) hK.map_eq
  rw [Measure.map_apply (hL.prodMk hY) hS, Measure.compProd_apply hS] at he
  have h0 : P ((fun ω => (L ω,Y ω)) ⁻¹' (Prod.snd ⁻¹' Eᶜ : Set (B × T))) = 0 :=
    ae_iff.mp h
  have hi : (∫⁻ b, K b Eᶜ ∂P.map L) = 0 := he.symm.trans h0
  exact ((lintegral_eq_zero_iff (K.measurable_coe hE.compl)).mp hi).mono fun b hb => ae_iff.mpr hb

end SHEUnified.Group11.Fibre.Decode
#print axioms SHEUnified.Group11.Fibre.Decode.joint_event_transfer
