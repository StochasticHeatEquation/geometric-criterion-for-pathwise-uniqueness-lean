import Unified.Local18.ZeroDrivers
import Unified.Local18.Drivers
import Unified.ResolveSemigroup

/-!
At the canonical kernels it suffices to give ordered pairs of actual
solutions for nonzero starts. The two drivers may differ, as in the
ordered-survival coupling. The only comparison used is at time one.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ
universe v w

def whitePairs (γ : ℝ) : Prop :=
  ∀ μ ν : FM, μ ≠ 0 → ν ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (W V : WhiteNoise P F) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
      Gaussian.Solution W γ (μ+ν) X u ∧ Gaussian.Solution V γ μ Y v ∧
        ∀ᵐ ω ∂P, (Y 1 ω : Measure ℝ) ≤ (X 1 ω : Measure ℝ)

def jumpPairs (b : Stable.Index) (γ : ℝ) : Prop :=
  ∀ μ ν : FM, μ ≠ 0 → ν ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (N M : Stable.MarkedPRM b P F) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
      Stable.LocalSolution N γ (μ+ν) X u ∧ Stable.LocalSolution M γ μ Y v ∧
        ∀ᵐ ω ∂P, (Y 1 ω : Measure ℝ) ≤ (X 1 ω : Measure ℝ)

variable {γ : ℝ} {b : Stable.Index}

theorem white_data (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (pair : whitePairs.{v} γ) :
    whiteMarginal.{v} (whiteKernel.{v} hg 1) γ ∧ orderedSamples.{v} (whiteKernel.{v} hg 1) := by
  constructor
  · intro μ hm
    obtain ⟨Ω,m,P,p,F,ic,ir,W,V,X,Y,u,v,hx,hy,_⟩ := pair μ μ hm hm
    exact ⟨Ω,m,P,p,F,ic,ir,V,Y,v,hy,white_from_state (white_start_iff.mp hy).2 1⟩
  · intro μ ν hm hn
    obtain ⟨Ω,m,P,p,F,ic,ir,W,V,X,Y,u,v,hx,hy,ord⟩ := pair μ ν hm hn
    exact ⟨Ω,m,P,p,X 1,Y 1,(hx.paths.adapted 1).mono (F.le _) le_rfl,
      (hy.paths.adapted 1).mono (F.le _) le_rfl, white_from_state (white_start_iff.mp hx).2 1,
      white_from_state (white_start_iff.mp hy).2 1,ord⟩

theorem jump_data (hg : 1/b.val ≤ γ ∧ γ < 1) (pair : jumpPairs.{v} b γ) :
    jumpMarginal.{v} (jumpKernel.{v} (b := b) hg 1) b γ ∧
    orderedSamples.{v} (jumpKernel.{v} (b := b) hg 1) := by
  constructor
  · intro μ hm
    obtain ⟨Ω,m,P,p,F,ic,ir,N,M,X,Y,u,v,hx,hy,_⟩ := pair μ μ hm hm
    exact ⟨Ω,m,P,p,F,ic,ir,M,Y,v,hy,jump_from_state (jump_start_iff.mp hy).2 1⟩
  · intro μ ν hm hn
    obtain ⟨Ω,m,P,p,F,ic,ir,N,M,X,Y,u,v,hx,hy,ord⟩ := pair μ ν hm hn
    exact ⟨Ω,m,P,p,X 1,Y 1,(hx.paths.adapted 1).mono (F.le _) le_rfl,
      (hy.paths.adapted 1).mono (F.le _) le_rfl, jump_from_state (jump_start_iff.mp hx).2 1,
      jump_from_state (jump_start_iff.mp hy).2 1,ord⟩

def canonicalData (K : ℝ≥0 → Kernel FM FM) (γ : ℝ) : Prop :=
  (∃ hg : 1/(2:ℝ) ≤ γ ∧ γ < 1, K = whiteKernel.{v} hg ∧ whitePairs.{v} γ) ∨
  (∃ (b : Stable.Index) (hg : 1/b.val ≤ γ ∧ γ < 1),
    K = jumpKernel.{v} (b := b) hg ∧ jumpPairs.{v} b γ)

/-- The upper part of hitEstimates at the original one-time kernels.
The ordered-pair, zero-state, bridge, survival and detector inputs are explicit.
No zero-mean, density, regularity or moment assumption is supplied. -/
theorem canonical_unit_upper (K : ℝ≥0 → Kernel FM FM) {A R c D : ℝ}
    (sol : canonicalData.{v} K γ) (zero : K 1 0 = Measure.dirac 0) (me : MeasurableSet unitEvent)
    (back : ∀ μ, μ ≠ 0 → backwardAt.{w} (K 1) μ γ c D)
    (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  rcases sol with ⟨hg,rfl,pair⟩ | ⟨b,hg,rfl,pair⟩
  · obtain ⟨law,ord⟩ := white_data hg pair
    exact driver_unit_upper_absorbing.{v,w,v} _ (Or.inl ⟨hg.1,law⟩) zero me ord back surv ha hr hg.2 hc hd
  obtain ⟨law,ord⟩ := jump_data hg pair
  exact driver_unit_upper_absorbing.{v,w,v} _ (Or.inr ⟨b,hg.1,law⟩) zero me ord back surv ha hr hg.2 hc hd

end Unified.Local18
