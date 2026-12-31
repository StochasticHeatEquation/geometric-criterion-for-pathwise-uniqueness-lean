import FarGeometry

open MeasureTheory Filter Set SheTheorem Group06.Disjoint
open scoped NNReal ENNReal Topology
noncomputable section
namespace FarPair

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {s v : ℝ≥0}
    {X Y I J : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ → ℝ}

theorem walshOn (W : WhiteNoise P F) (hsv : s ≤ v)
    (hp : PredictableField F H) (hq : PredictableField F K)
    (hi : LocallySquareIntegrable P H) (hj : LocallySquareIntegrable P K)
    (U V : ℝ≥0 → Set ℝ) (hd : ∀ t ∈ Ioc s v, Disjoint (U t) (V t))
    (hu : ∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc s v → z.2.2 ∉ U z.1.toNNReal → zeroExtendField H z = 0)
    (hv : ∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc s v → z.2.2 ∉ V z.1.toNNReal → zeroExtendField K z = 0)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω ∧ 0 ≤ Y t ω)
    (ex : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, X t ω = X s ω +
      (localIntegral W hp hi t ω - localIntegral W hp hi s ω))
    (ey : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, Y t ω = Y s ω +
      (localIntegral W hq hj t ω - localIntegral W hq hj s ω)) :
    ProductResult P F s v X Y := by
  refine disjoint_walsh_product W hsv hp hq hi hj ?_ hx hy hn ex ey
  exact ae_product_zero ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))
    (fun z => z.1.toNNReal ∈ Ioc s v) (fun z => z.2.2)
    (zeroExtendField H) (zeroExtendField K)
    (fun z => U z.1.toNNReal) (fun z => V z.1.toNNReal)
    (fun z => hd z.1.toNNReal) hu hv

open Unified.Stable Unified.Stable.Localization
variable {a : Index} {D : MarkedPRM a P F} {f g : Ω × Point → ℝ}

theorem stableOn (hsv : s ≤ v)
    (hi : Compensated D f I) (hj : Compensated D g J)
    (U V : ℝ≥0 → Set ℝ) (hd : ∀ t ∈ Ioc s v, Disjoint (U t) (V t))
    (hu : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → z.2.2.1 ∉ U z.2.1 → f z = 0)
    (hv : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → z.2.2.1 ∉ V z.2.1 → g z = 0)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω ∧ 0 ≤ Y t ω)
    (ex : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, X t ω = X s ω + (I t ω - I s ω))
    (ey : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, Y t ω = Y s ω + (J t ω - J s ω)) :
    ProductResult P F s v X Y := by
  refine disjoint_stable_product hsv hi hj ?_ hx hy hn ex ey
  exact ae_product_zero (P.prod (intensity a)) (fun z => z.2.1 ∈ Ioc s v)
    (fun z => z.2.2.1) f g (fun z => U z.2.1) (fun z => V z.2.1)
    (fun z => hd z.2.1) hu hv

#print axioms walshOn
#print axioms stableOn
end FarPair
