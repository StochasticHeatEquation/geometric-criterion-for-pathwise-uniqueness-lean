import CMSourceSample
import CMSourceBounds

/-! The stable source moment pair in the exact extended conditional
expectation format consumed by the marked equation. No shift or
source-moment theorem is an assumption. The remaining lower and upper
bounds are on V, a sample of the ordinary field. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open SHEUnified.Group11.Source (Z)
variable {h : ℝ≥0} {ξ γ q M m₀ R : ℝ}

theorem moment_pair (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q) (hr : 0 < R)
    (hs : R^(1-γ)*ξ^γ + R^(1-q)*M ≤ m₀/2)
    {f : Ω × Point → ℝ} (mf : Measurable f) (hp : ∀ p, 0 ≤ f p)
    {E : Set Ω} {S : Kernel Ω Z}
    (iq : (∫⁻ ω, S ω univ ^ q ∂P) ≠ ∞) :
    let V := sample D s hh x hc f 0
    let J := markAt D s hh x hc
    (∀ᵐ ω ∂P, (S ω univ).toReal = changedMass a c ξ γ V J ω) →
    Integrable V P → Integrable (fun ω => (V ω)^q) P →
    (∀ᵐ ω ∂P, ω ∈ E → m₀ ≤ P[V | F s] ω ∧ P[fun u => (V u)^q | F s] ω ≤ M) →
    ∀ᵐ ω ∂P, ω ∈ E →
      (m₀/2)/(R^(1-γ)/gain a c) ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ ENNReal.ofReal ((c-1)^q*(1+M)) := by
  intro V J he iv ivq h
  have hva := sample_valid D s hh x hc hp
  have hx := (conditional_gain a hc hξ hg hg' hq hr hs (sample_meas D s hh x hc mf _)
    (markAt_meas D s hh x hc) (ae_of_all _ fun ω => (hva ω).1)
    (ae_of_all _ fun ω => (hva ω).2) iv ivq h).2.2
  have hm := Kernel.measurable_coe S MeasurableSet.univ
  have hi := (DotCM.Mix.first_moment (F:=F) hq.le iq).1
  have e : (fun ω => (S ω univ ^ q).toReal) =ᵐ[P] fun ω => changedMass a c ξ γ V J ω ^ q := by
    filter_upwards [he] with ω hω
    rw [← ENNReal.toReal_rpow,hω]
  have ce := (toReal_condLExp (F s) hm.aemeasurable hi).trans (condExp_congr_ae he)
  have cq := (toReal_condLExp (F s) (hm.pow_const q).aemeasurable iq).trans (condExp_congr_ae e)
  filter_upwards [hx,ce,cq,condLExp_ne_top (mΩ:=F s) iq] with ω h1 h2 h3 h4 hh'
  obtain ⟨hl,hu⟩ := h1 hh'
  refine ⟨hl.trans_eq h2.symm,?_⟩
  exact (ENNReal.ofReal_toReal h4).symm.trans_le (ENNReal.ofReal_le_ofReal (h3.trans_le hu))

theorem uniform_source_cost (a : Index) (hc : 1 < c) (hm : 0 < m₀) (hM : 0 ≤ M)
    (hg : 0 < γ) (hq : 1 < q) :
    ∃ R ξ₀ c₀ C : ℝ, 0 < R ∧ 0 < ξ₀ ∧ 0 < c₀ ∧ 0 < C ∧
      c₀ = (m₀/2)/(R^(1-γ)/gain a c) ∧ C = (c-1)^q*(1+M) ∧
      ∀ ξ ∈ Icc 0 ξ₀, R^(1-γ)*ξ^γ + R^(1-q)*M ≤ m₀/2 := by
  obtain ⟨R,ξ₀,hR,hξ,he⟩ := gain_parameters hm hM hg hq
  have h1 := gain_pos a hc
  have h2 := sub_pos.mpr hc
  exact ⟨R,ξ₀,_,_,hR,hξ,by positivity,by positivity,rfl,rfl,he⟩

end DotCM.Gate
#check @DotCM.Gate.moment_pair
#print axioms DotCM.Gate.moment_pair
#check @DotCM.Gate.uniform_source_cost
#print axioms DotCM.Gate.uniform_source_cost
