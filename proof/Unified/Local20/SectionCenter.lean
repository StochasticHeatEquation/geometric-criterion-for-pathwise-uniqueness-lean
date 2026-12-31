import Unified.Local20.SectionTests
import Mathlib.MeasureTheory.Function.L2Space

/-! Identify sectionwise conditional means from a Hilbert-valued identity.
The conclusion quantifies over space before the sample point. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20
variable {Ω Z : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ν : Measure Z} {K : Set Z} {X : Ω × Z → ℝ}

theorem section_center [SFinite ν] (hm : m₀ ≤ m)
    (hx : Measurable X) (hi : Integrable X (P.prod ν))
    (he : ∀ G : Set Ω, MeasurableSet[m₀] G →
      ∀ᵐ z ∂ν, (∫ ω in G, X (ω,z) ∂P) = 0) :
    ∀ᵐ z ∂ν, P[fun ω => X (ω,z) | m₀] =ᵐ[P] 0 := by
  obtain ⟨T,hT,ht⟩ := section_tests (m₀ := m₀) P hx
  have hs : ∀ᵐ z ∂ν, ∀ i ∈ T, (∫ ω in i.val, X (ω,z) ∂P) = 0 :=
    (ae_ball_iff hT).mpr fun i _ => he i.val i.property
  filter_upwards [hi.prod_left_ae,hs] with z hz h
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hz
    (fun _ _ _ => integrable_zero _ _ _) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro G hG _
  rw [ht z hz h G hG]
  simp

theorem section_hilbert [SigmaFinite ν] (hK : MeasurableSet K)
    {Y : Ω → Z →₂[ν] ℝ} (hy : Integrable Y P)
    (he : ∀ᵐ ω ∂P, Y ω =ᵐ[ν.restrict K] fun z => X (ω,z))
    (hi : Integrable X (P.prod (ν.restrict K)))
    {G : Set Ω} (hz : (∫ ω in G, Y ω ∂P) = 0) :
    ∀ᵐ z ∂ν.restrict K, (∫ ω in G, X (ω,z) ∂P) = 0 := by
  have hg := hi.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := G)) le_rfl)
  refine hg.integral_prod_right.ae_eq_zero_of_forall_setIntegral_eq_zero ?_
  intro A hA hfin
  have hf : ν (A ∩ K) ≠ ∞ := by rwa [Measure.restrict_apply hA, lt_top_iff_ne_top] at hfin
  let u := indicatorConstLp 2 (hA.inter hK) hf (1:ℝ)
  have ha := hg.mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  rw [← integral_prod_symm X ha, integral_prod X ha]
  calc
    _ = ∫ ω in G, ⟪u, Y ω⟫_ℝ ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he] with ω hw
      unfold u
      rw [L2.inner_indicatorConstLp_one, ← Measure.restrict_restrict hA]
      exact integral_congr_ae (ae_restrict_of_ae hw.symm)
    _ = 0 := by rw [integral_inner hy.integrableOn,hz,inner_zero_right]

theorem section_conditional [SigmaFinite ν] (hm : m₀ ≤ m) (hK : MeasurableSet K)
    {Y : Ω → Z →₂[ν] ℝ} (hy : Integrable Y P)
    (he : ∀ᵐ ω ∂P, Y ω =ᵐ[ν.restrict K] fun z => X (ω,z))
    (hx : Measurable X) (hi : Integrable X (P.prod (ν.restrict K)))
    (hz : P[Y | m₀] =ᵐ[P] 0) :
    ∀ᵐ z ∂ν.restrict K, P[fun ω => X (ω,z) | m₀] =ᵐ[P] 0 := by
  apply section_center hm hx hi
  intro G hG
  refine section_hilbert hK hy he hi ?_
  rw [← setIntegral_condExp hm hy hG, integral_congr_ae (ae_restrict_of_ae hz)]
  simp

end Unified.Local20

#check Unified.Local20.section_conditional
#print axioms Unified.Local20.section_center
#print axioms Unified.Local20.section_hilbert
#print axioms Unified.Local20.section_conditional
