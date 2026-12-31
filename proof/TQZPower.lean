import TQZWindow
import Unified.DotTakeover.StoppedShapeUnified

/-! The original nonzero finite start. Only the formulation of the solution
is changed, with the identical white noise or marked random measure. -/
noncomputable section
open MeasureTheory Set Filter Gen.Par.Physical
open scoped Topology ContDiff NNReal
namespace Unified.QuantZoom

variable {φ : ℝ → ℝ} {d a : ℝ}

open ProbabilityTheory
open SHEClosed.Actual.Regularity

variable {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ} {ν : FiniteMeasure ℝ}
    {D : Gen.Par.PathData Ω} {τ : ℝ}

open DotTakeover
def weak_test_data (hn : ν ≠ 0) (S : StoppedShapeUnified.PowerData Q F γ ν X u) :
    StoppedShapeAll.PowerData Q F γ ν X u :=
  match S with
  | .gaussian W H => .gaussian W ((gaussian_iff hn).mp H)
  | .stable i N H => .stable i N ((stable_iff hn).mp H.toLocal)

theorem weak_test_alpha (hn : ν ≠ 0) (S : StoppedShapeUnified.PowerData Q F γ ν X u) :
    StoppedShapeAll.alpha (weak_test_data hn S) = StoppedShapeUnified.alpha S := by
  cases S <;> rfl

variable (P : Gen.Par) (ha : 0 < a)
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "A₀" => Gen.Par.suiteOf s j₀ w b₀ f hj

theorem fixed_original [IsSFiniteKernel D.m]
    (hn : ν ≠ 0) (S : StoppedShapeUnified.PowerData Q F γ ν X u)
    (pa : P.α = StoppedShapeUnified.alpha S) (pj : P.j = P.α * γ) (sign : P.ShapeSign A₀ τ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hp : ∀ y, 0 ≤ φ y)
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) (had : a < d) (ha2 : a < 2)
    (ht : D.T = 4) (ver : ∀ᵐ o ∂Q, Gen.Par.Physical.Matches D X o) :
    (∫ p, P.adjoint A₀ τ (atH a p) (lift (tensor12 φ) p) (lift (tensorH12 φ) p)
      (lift (tensorT12 φ) p) (lift (tensorXX12 φ) p)
      ((win P D ha).now p) ∂boxVol Q D.T 1 a 2) ≤ 0 := by
  have e := pa.trans (weak_test_alpha hn S).symm
  exact fixed_adjoint P ha s j₀ w b₀ f hj (weak_test_data hn S) e
    (pj.trans (congrArg (fun v => v * γ) e)) sign hf hp hd hs had ha2 ht ver

/-- Existence formulation, independent of the path record chosen in R4. -/
theorem fixed_original_exists (hn : ν ≠ 0) (S : StoppedShapeUnified.PowerData Q F γ ν X u)
    (pa : P.α = StoppedShapeUnified.alpha S) (pj : P.j = P.α * γ) (sign : P.ShapeSign A₀ τ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hp : ∀ y, 0 ≤ φ y)
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) (had : a < d) (ha2 : a < 2) :
    ∃ D : Gen.Par.PathData Ω, IsSFiniteKernel D.m ∧ D.T = 4 ∧
      (∀ᵐ o ∂Q, Gen.Par.Physical.Matches D X o) ∧
      (∫ p, P.adjoint A₀ τ (atH a p) (lift (tensor12 φ) p) (lift (tensorH12 φ) p)
        (lift (tensorT12 φ) p) (lift (tensorXX12 φ) p)
        ((win P D ha).now p) ∂boxVol Q D.T 1 a 2) ≤ 0 := by
  obtain ⟨D,hk,ht,hv,_⟩ := realized_paths P ha (weak_test_data hn S) 4
  have h4 : D.T = 4 := by simpa using ht
  have ver := hv.mono fun _ h => h.1
  exact ⟨D,hk,h4,ver,fixed_original P ha s j₀ w b₀ f hj hn S pa pj sign hf hp hd hs had ha2 h4 ver⟩

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.weak_test_data
#print axioms Unified.QuantZoom.weak_test_alpha
#print axioms Unified.QuantZoom.fixed_original
#print axioms Unified.QuantZoom.fixed_original_exists
