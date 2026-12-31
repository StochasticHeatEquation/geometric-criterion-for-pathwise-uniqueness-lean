import CMSourcePrice

/-! Conditional bounds with explicit constants for the increased
stable source. Z is the normalized lower-half mark (take it to be 1
off the edit event). V is the sampled unedited density, zero off it.
The hypotheses on V remain genuine analytic obligations. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

open DotCM.Mix (cond_sum)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s : ℝ≥0} {ξ γ q M m₀ R : ℝ}

set_option maxHeartbeats 2400000 in
theorem conditional_gain (hc : 1 < c) (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1)
    (hq : 1 < q) (hr : 0 < R)
    (hs : R^(1-γ)*ξ^γ + R^(1-q)*M ≤ m₀/2)
    {V Z : Ω → ℝ} (mv : Measurable V) (mz : Measurable Z)
    (hv : ∀ᵐ ω ∂P, 0 ≤ V ω)
    (hz : ∀ᵐ ω ∂P, Z ω ∈ Icc 1 c ∧ rank a c (Z ω) < 1/2)
    (iv : Integrable V P) (iq : Integrable (fun ω => (V ω)^q) P)
    {E : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ E →
      m₀ ≤ P[V | F s] ω ∧ P[fun u => (V u)^q | F s] ω ≤ M) :
    let Y := changedMass a c ξ γ V Z
    Integrable Y P ∧ Integrable (fun ω => (Y ω)^q) P ∧
    ∀ᵐ ω ∂P, ω ∈ E →
      (m₀/2)/(R^(1-γ)/gain a c) ≤ P[Y | F s] ω ∧
      P[fun u => (Y u)^q | F s] ω ≤ (c-1)^q*(1+M) := by
  intro Y
  let A := R^(1-γ)*ξ^γ
  let B := R^(1-γ)/gain a c
  let D := R^(1-q)
  let Q := fun ω => (V ω)^q
  let W := fun ω => (Y ω)^q
  let J : Ω → ℝ := fun _ => 1
  let H : Ω → ℝ := fun _ => A
  have hB : 0 < B := div_pos (by positivity) (gain_pos a hc)
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 < c-1 := by linarith
  have e : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ (c-1)*(1+Q ω) ∧
      W ω ≤ (c-1)^q*(1+Q ω) ∧ V ω ≤ A + B*Y ω + D*Q ω := by
    filter_upwards [hv,hz] with ω h1 h2
    exact cost_pair a hc h2.1 h2.2 hξ hg hg' hq hr h1
  have ij : Integrable J P := integrable_const _
  have ih : Integrable H P := integrable_const _
  have my := changed_meas a c ξ γ mv mz
  have iy : Integrable Y P := by
    refine ((ij.add iq).const_mul (c-1)).mono' my.aestronglyMeasurable ?_
    filter_upwards [e] with ω h1
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2.1
  have iw : Integrable W P := by
    have mw : Measurable W := by unfold W Y; fun_prop
    refine ((ij.add iq).const_mul ((c-1)^q)).mono' mw.aestronglyMeasurable ?_
    filter_upwards [e] with ω h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1.1 q)]
    exact h1.2.2.1
  have i1 : Integrable (H + B • Y) P := ih.add (iy.const_mul B)
  have i2 : Integrable (H + B • Y + D • Q) P := i1.add (iq.const_mul D)
  have i3 : Integrable ((c-1)^q • (J+Q)) P := (ij.add iq).const_mul _
  have h1 := condExp_mono (m:=F s) iv i2 (e.mono fun _ he => he.2.2.2)
  have h2 := condExp_mono (m:=F s) iw i3 (e.mono fun _ he => he.2.2.1)
  refine ⟨iy,iw,?_⟩
  filter_upwards [h,h1,h2,cond_sum (F:=F) s ih iy B,cond_sum (F:=F) s i1 iq D,
    condExp_smul (μ:=P) ((c-1)^q) (J+Q) (F s),condExp_add ij iq (F s)] with
      ω hω hlow hupp e1 e2 e3 e4 he
  have eh : P[H | F s] ω = A := congrFun (condExp_const (μ:=P) (F.le s) A) ω
  have ej : P[J | F s] ω = 1 := congrFun (condExp_const (μ:=P) (F.le s) (1:ℝ)) ω
  obtain ⟨l,u⟩ := hω he
  change P[Q | F s] ω ≤ M at u
  rw [e2,e1,eh] at hlow
  rw [e3,Pi.smul_apply,smul_eq_mul,e4,Pi.add_apply,ej] at hupp
  refine ⟨(div_le_iff₀' hB).mpr ?_,hupp.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl u) (by positivity))⟩
  change A + D*M ≤ m₀/2 at hs
  linarith only [l,hlow,hs,mul_le_mul_of_nonneg_left u hD]

end DotCM.Gate
#check @DotCM.Gate.conditional_gain
#print axioms DotCM.Gate.conditional_gain
