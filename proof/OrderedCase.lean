import OrderedInput

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


open Unified.Couple
def baseHeat (ν : FiniteMeasure ℝ) (s : ℝ) :=
  ∫⁻ y, ENNReal.ofReal (heatKernel s (-y)) ∂ν.toMeasure

structure OrderedCase (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (α γ k c C : ℝ) (J : ℕ) where
  ξ : ℝ
  A : Set ℝ
  d : ℝ
  π : Measure ℝ
  πprob : IsProbabilityMeasure π
  μ : FiniteMeasure ℝ
  ν : FiniteMeasure ℝ
  X : Paths.Process Ω
  Y : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  hξ : 0 < ξ
  interval : A.OrdConnected
  pos : 0 < d
  between : c * (meshScale J : ℝ)^(k+1/2) ≤ d ∧ d ≤ C * (meshScale J : ℝ)^(k+1/2)
  starts : μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π
  fourth : (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*(meshScale J : ℝ)^2)
  heat : ∀ s ∈ Set.Icc (meshScale J : ℝ) 1, baseHeat ν (100*s) ≤ ENNReal.ofReal (C*s^k)
  driven :
    (α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
      WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
      WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
    (Bornology.IsBounded A ∧ ∃ (a : Stable.Index) (N : Stable.MarkedPRM a P F), α = a.val ∧
      JumpEquation N (shifted A ξ γ) μ X u ∧ JumpEquation N (shifted A ξ γ) ν Y v)
  ordered : ∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)

variable {α γ k c C : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem OrderedCase.gap (z : OrderedCase P F α γ k c C J) :
    (z.μ.mass : ℝ) - (z.ν.mass : ℝ) = z.d := by
  have := z.πprob
  have hm := congrArg (fun ν : Measure ℝ => (ν Set.univ).toReal) z.starts
  simp only [Measure.add_apply, Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal z.pos.le, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at hm
  change (z.μ.mass : ℝ) = (z.ν.mass : ℝ) + z.d at hm
  linarith

theorem OrderedCase.likelihood
    (z : OrderedCase P F α γ k c C J) (hγ : 1/α ≤ γ) (hγ' : γ < 1) :
    Likelihood P F z.X z.Y z.d := by
  rcases z.driven with ⟨h,_,W,hx,hy⟩ | ⟨hA,a,N,h,hx,hy⟩
  · rw [h] at hγ
    exact white_likelihood z.hξ (by linarith) hγ'.le hx hy z.pos z.gap z.ordered
  · rw [h] at hγ
    exact jump_likelihood z.interval.measurableSet hA z.hξ hγ hγ' hx hy z.pos z.gap z.ordered

end SHEUnified.DC30
end
#check SHEUnified.DC30.OrderedCase.gap
#print axioms SHEUnified.DC30.OrderedCase.gap
#check SHEUnified.DC30.OrderedCase.likelihood
#print axioms SHEUnified.DC30.OrderedCase.likelihood
