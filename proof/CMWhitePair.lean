import CMWhiteOrder

/-! From ordinary and edited field statistics to the conditional
source pair. No moment of the source is assumed except the global
finiteness already present in the moment equation data. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DotCM.Mix
open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active active_bounds cutoff_estimate)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {s : ℝ≥0}
    {ξ γ q R M N m₀ : ℝ} {u v : Ω × Z → ℝ}

def boxInputs (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0) (E : Set Ω)
    (u v : Ω × Z → ℝ) (γ q m₀ M N : ℝ) : Prop :=
  (∀ᵐ ω ∂P, Integrable (fun z => u (ω,z)) boxLaw ∧
    Integrable (fun z => u (ω,z)^q) boxLaw ∧
    Integrable (fun z => v (ω,z)^(γ*q)) boxLaw ∧
    ∀ᵐ z ∂boxLaw, u (ω,z) ≤ v (ω,z)) ∧
  Integrable (average u) P ∧ Integrable (powerMean u q) P ∧
  Integrable (powerMean v (γ*q)) P ∧
  ∀ᵐ ω ∂P, ω ∈ E → m₀ ≤ P[average u | F s] ω ∧
    P[powerMean u q | F s] ω ≤ M ∧ P[powerMean v (γ*q) | F s] ω ≤ N

theorem white_pair (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q) (hr : 0 < R)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p) (hu : ∀ p, 0 ≤ u p)
    {E : Set Ω} (hs : R^(1-γ)*ξ^γ + R^(1-q)*M ≤ m₀/2)
    (hi : boxInputs P F s E u v γ q m₀ M N)
    (iq : (∫⁻ ω, whiteCharge ξ γ mv ω univ ^ q ∂P) ≠ ∞) :
    let S := whiteCharge ξ γ mv
    ∀ᵐ ω ∂P, ω ∈ E →
      (m₀/2)/(2*R^(1-γ)) ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ ENNReal.ofReal N := by
  intro S
  obtain ⟨hf,iu,im,in',hi⟩ := hi
  let Y := fun ω => (S ω univ).toReal
  let T := fun ω => (S ω univ ^ q).toReal
  let A := R^(1-γ)*ξ^γ
  let B := 2*R^(1-γ)
  let D := R^(1-q)
  let H : Ω → ℝ := fun _ => A
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hme := Kernel.measurable_coe S MeasurableSet.univ
  have ih : Integrable H P := integrable_const _
  have is := (first_moment (F:=F) hq.le iq).1
  have iy : Integrable Y P := integrable_toReal_of_lintegral_ne_top hme.aemeasurable is
  have it : Integrable T P :=
    integrable_toReal_of_lintegral_ne_top (hme.pow_const q).aemeasurable iq
  have i1 : Integrable (H + B • Y) P := ih.add (iy.const_mul B)
  have i2 : Integrable (H + B • Y + D • powerMean u q) P := i1.add (im.const_mul D)
  have h1 := condExp_mono (m:=F s) iu i2 (hf.mono fun ω e =>
    charge_lower hξ hg hg' hq hr mv hv hu ω e.1 e.2.1 e.2.2.1 e.2.2.2)
  have h2 : T ≤ᵐ[P] powerMean v (γ*q) := by
    filter_upwards [hf] with ω e
    unfold T
    rw [← ENNReal.toReal_rpow]
    exact charge_upper hξ hg hg' hq mv hv ω e.2.2.1
  have e1 := toReal_condLExp (F s) hme.aemeasurable is
  have e2 := toReal_condLExp (F s) (hme.pow_const q).aemeasurable iq
  filter_upwards [hi,h1,condExp_mono (m:=F s) it in' h2,cond_sum (F:=F) s ih iy B,
    cond_sum (F:=F) s i1 im D,e1,e2,condLExp_ne_top (mΩ:=F s) iq] with
    ω hω hlow hupp e₁ e₂ e₃ e₄ hf' hE
  have eh : P[H | F s] ω = A := congrFun (condExp_const (μ:=P) (F.le s) A) ω
  obtain ⟨l,i,j⟩ := hω hE
  rw [e₂,e₁,eh] at hlow
  refine ⟨?_,(ENNReal.ofReal_toReal hf').symm.trans_le
    (ENNReal.ofReal_le_ofReal (e₄.trans_le (hupp.trans j)))⟩
  rw [e₃]
  apply (div_le_iff₀' hB).mpr
  change A + D*M ≤ m₀/2 at hs
  change m₀/2 ≤ B * P[Y | F s] ω
  linarith only [l,hlow,hs,mul_le_mul_of_nonneg_left i hD]

end DotCM.Mix
#check @DotCM.Mix.white_pair
#print axioms DotCM.Mix.white_pair
