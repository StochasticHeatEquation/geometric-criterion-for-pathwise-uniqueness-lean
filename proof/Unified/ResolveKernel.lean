import Unified.ResolveKernelMoments

/-! A universal Markov kernel from conditional Laplace evaluations. The
choice on invalid moment sequences and nonregular codes is immaterial. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
namespace Decode



variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ Y : Ω → State} {d : List ProbeIndex → State → ℝ}

theorem conditional_moment (hm : ∀ i, Measurable (d i)) (hx : Measurable ξ) (hy : Measurable Y)
    (i : List ProbeIndex) (hb : ∀ᵐ ω ∂P, d i (ξ ω) ∈ Icc 0 1)
    (he : ∀ A : Set State, MeasurableSet A →
      (∫ ω in ξ ⁻¹' A, Real.exp (-Gaussian.pair (Y ω) (determiningTest i)) ∂P) =
      ∫ ω in ξ ⁻¹' A, d i (ξ ω) ∂P) :
    ∀ᵐ x ∂P.map ξ, d i x = ∫ z, monomial i z ∂condDistrib (code ∘ Y) ξ P x := by
  have hz := measurable_code.comp hy
  have hf := (monomial i).continuous.stronglyMeasurable
  have hi : Integrable (fun ω => monomial i ((code ∘ Y) ω)) P :=
    (integrable_const ‖monomial i‖).mono' (hf.comp_measurable hz).aestronglyMeasurable
      (ae_of_all _ fun _ => (monomial i).norm_coe_le_norm _)
  have hd : Integrable (fun ω => d i (ξ ω)) P := by
    refine (integrable_const (1:ℝ)).mono' ((hm i).comp hx).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hw
    exact (Real.norm_of_nonneg hw.1).trans_le hw.2
  rw [ae_map_iff hx.aemeasurable (measurableSet_eq_fun (hm i)
    (hf.integral_kernel (κ:=condDistrib (code ∘ Y) ξ P)).measurable)]
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib hx hz.aemeasurable hf hi)
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hi
    (fun _ _ _ => hd.integrableOn) ?_ ?_
  · intro S hS _
    obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    simpa only [Function.comp_apply,monomial_code] using (he A hA).symm
  · exact ((hm i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end Decode
open Decode

theorem kernel (d : List ProbeIndex → State → ℝ) (hm : ∀ i, Measurable (d i)) :
    ∃ K : Kernel State State, IsMarkovKernel K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ Y : Ω → State}, Measurable ξ → Measurable Y →
      (∀ᵐ ω ∂P, Y ω ∈ Shift.regularMeasures) →
      (∀ i, ∀ᵐ ω ∂P, d i (ξ ω) ∈ Icc 0 1) →
      (∀ i (A : Set State), MeasurableSet A →
        (∫ ω in ξ ⁻¹' A, Real.exp (-Gaussian.pair (Y ω) (determiningTest i)) ∂P) =
        ∫ ω in ξ ⁻¹' A, d i (ξ ω) ∂P) → P.map Y = (P.map ξ).bind K := by
  refine ⟨(law d hm).map unpack,Kernel.IsMarkovKernel.map _ meas_unpack,?_⟩
  intro Ω m P inst ξ Y hx hy hreg hb he
  have hcond : (fun x => law d hm x) =ᵐ[P.map ξ] fun x => condDistrib (code ∘ Y) ξ P x := by
    filter_upwards [ae_all_iff.mpr fun i => conditional_moment hm hx hy i (hb i) (he i)] with x h
    let μ : ProbabilityMeasure Box := ⟨condDistrib (code ∘ Y) ξ P x, inferInstance⟩
    change restore (fun i => d i x) = _
    rw [show (fun i => d i x) = encode μ from funext h]
    exact restore_spec μ
  have hmap : (P.map ξ).bind (law d hm) = P.map (code ∘ Y) :=
    (Measure.bind_congr_right hcond).trans
      (condDistrib_comp_map hx.aemeasurable (measurable_code.comp hy).aemeasurable)
  have hres := Measure.map_bind (m:=P.map ξ) (law d hm).measurable.aemeasurable
    meas_unpack.aemeasurable
  rw [hmap,Measure.map_map meas_unpack (measurable_code.comp hy)] at hres
  refine (Measure.map_congr ?_).trans (hres.trans ?_)
  · exact hreg.mono fun ω hw => (unpack_code hw).symm
  · exact Measure.bind_congr_right (ae_of_all _ fun x =>
      ((law d hm).map_apply meas_unpack x).symm)

end Unified.Resolve
#print axioms Unified.Resolve.kernel
