import CMFiniteCharge

/-! Actual Gaussian source mass and q-integrability. No difference equation is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active active_bounds)
variable {u v : Ω × Z → ℝ} {E : Set Ω} {ξ l M N : ℝ}

theorem white_ready (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p)
    (hi : boxInputs P F s E u v γ q l M N) : FiniteCharge P (whiteCharge ξ γ mv) q := by
  have hs := hi.1.mono (fun _ he => he.2.2.1)
  refine finite_of_cost (zero_lt_one.trans hq).le ?_ hi.2.2.2.1
    (hs.mono fun ω hω => charge_upper hξ hg hg' hq mv hv ω hω)
  filter_upwards [hs] with ω hω
  have i := response_int hξ hg hg' hq mv hv ω hω
  rw [boxLaw,integrable_smul_measure (by norm_num : (8:ℝ≥0∞) ≠ 0) (by finiteness)] at i
  let g := fun z => 4 * active ξ γ (v (ω,z))
  have j : Integrable g area := i.const_mul _
  have hp : 0 ≤ᵐ[area] g :=
    ae_of_all _ fun _ => mul_nonneg (by norm_num) (active_bounds hξ hg.le hg'.le (hv _)).1
  dsimp only [whiteCharge,Kernel.coe_mk]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ((hasFiniteIntegral_iff_ofReal hp).mp j.hasFiniteIntegral).ne

end DotCM.Mix
#check @DotCM.Mix.white_ready
#print axioms DotCM.Mix.white_ready
