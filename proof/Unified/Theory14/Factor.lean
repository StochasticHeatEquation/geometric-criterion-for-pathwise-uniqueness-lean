import Unified.Theory14.Support

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- For a standard Borel source, a full event projects onto a full event,
even when the image is not known to be measurable. -/
theorem ae_image [StandardBorelSpace Ω] [MeasurableEq Z] {f : Ω → Z} (hf : Measurable f)
    {q : Z → Prop} (h : ∀ᵐ ω ∂P, q (f ω)) : ∀ᵐ z ∂P.map f, q z := by
  have : Nonempty Ω := ⟨h.exists.choose⟩
  obtain ⟨B,hB,mB,pB⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hh : ∀ᵐ z ∂P.map f, ∀ᵐ ω ∂condDistrib id f P z, ω ∈ Bᶜ ∧ f ω = z := by
    apply Measure.ae_ae_of_ae_compProd (p := fun x => x.2 ∈ Bᶜ ∧ f x.2 = x.1)
    rw [compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      ((measurable_snd mB.compl).inter (measurableSet_eq_fun (hf.comp measurable_snd)
        measurable_fst))).mpr
    filter_upwards [ae_iff.mpr (show P {ω | ¬ ω ∈ Bᶜ} = 0 by simpa using pB)] with ω hw
    exact ⟨hw,rfl⟩
  filter_upwards [hh] with z hz
  obtain ⟨ω,hw,rfl⟩ := hz.exists
  exact of_not_not fun bad => hw (hB bad)

/-- A single-valued relation holding almost surely for the joint law
has a measurable section on a measurable set of full count law.
The nonnegative conditional integral avoids any moment assumption. -/
theorem terminal_section {N : Ω → Z} (hn : Measurable N) {Y : Ω → State d}
    (hy : Measurable Y) (R : Z → State d → Prop)
    (uniq : ∀ z u w, R z u → R z w → u = w)
    (joint : ∀ᵐ p ∂P.map (fun ω => (N ω,Y ω)), R p.1 p.2) :
    ∃ (V : Z → State d) (G : Set Z), Measurable V ∧ MeasurableSet G ∧
      (∀ᵐ ω ∂P, N ω ∈ G ∧ Y ω = V (N ω)) ∧ ∀ z ∈ G, R z (V z) := by
  have hf : ∀ᵐ z ∂P.map N, ∀ᵐ y ∂condDistrib Y N P z, R z y := by
    apply Measure.ae_ae_of_ae_compProd (p := fun p => R p.1 p.2)
    rwa [compProd_map_condDistrib hn.aemeasurable hy.aemeasurable]
  obtain ⟨B,hB,mB,pB⟩ := exists_measurable_superset_of_null (ae_iff.mp hf)
  let V (z : Z) (i : Fin d) := (∫⁻ y, (y i : ℝ≥0∞) ∂condDistrib Y N P z).toNNReal
  have mv : Measurable V := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).coe_nnreal_ennreal.lintegral_kernel
      (κ := condDistrib Y N P)).ennreal_toNNReal
  have ok (z : Z) (hz : z ∈ Bᶜ) : R z (V z) := by
    have hr : ∀ᵐ y ∂condDistrib Y N P z, R z y := of_not_not fun bad => hz (hB bad)
    obtain ⟨u,hu⟩ := hr.exists
    have hv : V z = u := by
      funext i
      have eq : (fun y : State d => (y i : ℝ≥0∞)) =ᵐ[condDistrib Y N P z]
          fun _ => (u i : ℝ≥0∞) := by
        filter_upwards [hr] with y hh
        rw [uniq z y u hh hu]
      simp [V,lintegral_congr_ae eq]
    rwa [hv]
  refine ⟨V,Bᶜ,mv,mB.compl,?_,ok⟩
  have full : ∀ᵐ z ∂P.map N, z ∈ Bᶜ := ae_iff.mpr (by simpa using pB)
  filter_upwards [ae_of_ae_map hn.aemeasurable full,
    ae_of_ae_map (hn.prodMk hy).aemeasurable joint] with ω hw hr
  exact ⟨hw,uniq _ _ _ hr (ok _ hw)⟩

#print axioms ae_image
#print axioms terminal_section
end Unified.Theory14
