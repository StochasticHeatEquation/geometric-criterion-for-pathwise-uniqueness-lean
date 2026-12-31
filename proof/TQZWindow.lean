import TQZPoint
import Real15

/-! The fixed QZ box for the actual solution. The assignment of a particular
version of the paths does not affect this tensor test. -/
noncomputable section
open MeasureTheory Set Filter Gen.Par.Physical
open scoped Topology ContDiff NNReal
namespace Unified.QuantZoom

variable {φ : ℝ → ℝ} {d a : ℝ}

open Gen.Par (PathData clockVol suiteOf)
open ProbabilityTheory
open DotTakeover.StoppedShapeAll
open DotTakeover.ShapeTransform
variable {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ} {ν : FiniteMeasure ℝ}
    {D : PathData Ω} {τ : ℝ}
variable (P : Gen.Par) (ha : 0 < a)
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "A₀" => suiteOf s j₀ w b₀ f hj

theorem fixed_window (S : PowerData Q F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S * γ) (sign : P.ShapeSign A₀ τ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hp : ∀ y, 0 ≤ φ y)
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) (had : a < d) (ha2 : a < 2) :
    (∫ y, (∫ t, expected P A₀ Q X a ha τ (tensor12 φ) (tensorH12 φ)
      (tensorT12 φ) (tensorXX12 φ) y.1 y.2 t ∂clockVol 4)
      ∂(space 1).prod (cut a 2)) ≤ 0 := by
  obtain ⟨K,box⟩ := fixed_box hf hp hd hs had
  obtain ⟨ia,ib,ic⟩ := fixed_box_l1 Q a τ hf hd hs
  have e := window_drift (T := (4 : ℝ≥0)) (φ := tensor12 φ) (dh := tensorH12 φ)
    (ds := tensorT12 φ) (dx := tensorX12 φ) (dxx := tensorXX12 φ) (K := K) P ha s j₀ w b₀ f hj S pa pj
    ha2.le (show (0:ℝ) ≤ 1 by norm_num) (by simpa using box) sign
    (by simpa using ia) (by simpa using ib) (by simpa using ic)
  simpa using e

theorem fixed_adjoint [IsSFiniteKernel D.m]
    (S : PowerData Q F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S * γ) (sign : P.ShapeSign A₀ τ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hp : ∀ y, 0 ≤ φ y)
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) (had : a < d) (ha2 : a < 2)
    (ht : D.T = 4) (ver : ∀ᵐ o ∂Q, Gen.Par.Physical.Matches D X o) :
    (∫ p, P.adjoint A₀ τ (atH a p) (lift (tensor12 φ) p) (lift (tensorH12 φ) p)
      (lift (tensorT12 φ) p) (lift (tensorXX12 φ) p)
      ((win P D ha).now p) ∂boxVol Q D.T 1 a 2) ≤ 0 := by
  obtain ⟨ia,ib,ic⟩ := fixed_physical_l1 a τ hf hd hs (boxVol Q D.T 1 a 2)
  have ig := adj_l1 (D := D) P ha A₀ ia ib ic
  have e := read_adj P ha A₀ ver ig
  rw [ht] at e
  rw [ht]
  exact le_of_eq_of_le e
    (fixed_window P ha s j₀ w b₀ f hj S pa pj sign hf hp hd hs had ha2)

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.fixed_window
#print axioms Unified.QuantZoom.fixed_adjoint
