import R5Equation
import R5ObsZoom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {A : Set Ω} {f : ℝ → ℝ}

open SHEClosed.Actual.Limit (Plane)
variable {h : ℝ≥0} {ξ : ℝ} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

def unscaled (ξ γ : ℝ) (Y : Paths.Process Ω) (C : NoiseSet) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.sqrt 2 * (∫ r in Ioc (0:ℝ) (t:ℝ),
    ∫ y : ℝ, tested ξ γ Y φ r.toNNReal ω y * unitCell C (r,y))

def scaled (h : ℝ≥0) (k x ξ γ : ℝ) (Y : Paths.Process Ω)
    (C : NoiseSet) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  (h:ℝ)^(-k-1/2) * unscaled ξ γ Y C (Zoom.pullTest h x f) (h*t) ω

theorem white_raw (hξ : 0 < ξ) (hγ : 1/2 ≤ γ ∧ γ < 1) (hh : 0 < h) (x : ℝ)
    {d : Ω → State} (sol : OrdinarySolution W ξ γ d X)
    (pv : Paths.PredictableField F.predictable (leftDensity Y))
    (C : NoiseSet)
    (tr : ∀ φ, IsTest φ → ∃ (p : PredictableField F (tested ξ γ Y φ))
        (i : LocallySquareIntegrable P (tested ξ γ Y φ)),
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (drift Y φ ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (Y t ω) φ = pair (d ω) φ +
          1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift Y φ ω r) +
          Real.sqrt 2 * localIntegral W p i t ω + unscaled ξ γ Y C φ t ω)
    (hA : MeasurableSet[F 0] A)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure) :
    let k := Physical.powerIndex 2 γ
    let b := zoomFixed (whole hξ) hh k x
    let U := Zoom.field h k x (leftDensity X)
    let V := Zoom.field h k x (leftDensity Y)
    let Δ := selected A (Zoom.process h k x X) (Zoom.process h k x Y)
    (∀ φ, IsTest φ → ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0),
      sourceTest S (block 0 t φ) ω = A.indicator (scaled h k x ξ γ Y C φ t) ω) →
    ∀ g : WhiteInput (Zoom.noise W hh x) (Tail.window 0 1 (coeff A b γ U V)),
      WeakWhiteSigned g Δ 0 S := by
  intro k b U V Δ hs g φ hφ
  have hp := Zoom.isTest hh x hφ
  obtain ⟨px,ix,hx⟩ := sol.equation _ hp
  obtain ⟨py,iy,hy⟩ := tr _ hp
  obtain ⟨p1,i1,h1⟩ := obs_zoom (W:=W) hξ hγ hh x sol.data.predictable hφ px ix
  obtain ⟨p2,i2,h2⟩ := obs_zoom (W:=W) hξ hγ hh x pv hφ py iy
  have hm : MeasurableSet[Zoom.changed F hh 0] A := by
    change MeasurableSet[F (h*0)] A
    rwa [mul_zero]
  have hJ := obs_mask b hm hφ p2 p1 i2 i1 g
  filter_upwards [hx,hy,h1,h2,hJ,hs φ hφ,zoom_order hh k x ho]
    with ω hω hv hv1 hv2 hi hS hr
  intro t ht
  obtain ⟨_,_,hd,he⟩ := hω.2 (h*t)
  obtain ⟨hD,hE⟩ := hv (h*t)
  obtain ⟨a1,e1⟩ := dilate_equation hh k x hφ (X:=X) (ω:=ω) (g:=d ω)
    (J:=Real.sqrt 2 * localIntegral W px ix (h*t) ω) (B:=0) t hd (by rwa [add_zero])
  obtain ⟨a2,e2⟩ := dilate_equation hh k x hφ (X:=Y) (ω:=ω) (g:=d ω) t hD hE
  rw [hi t ht]
  refine selected_equation (J:=fun t w => Real.sqrt 2 * localIntegral (Zoom.noise W hh x) p1 i1 t w)
    (L:=fun t w => Real.sqrt 2 * localIntegral (Zoom.noise W hh x) p2 i2 t w)
    (B:=scaled h k x ξ γ Y C φ) (d:=fun w => pair (Physical.focus h k x (d w)) φ)
    hφ t hr a1 a2 ?_ ?_ (hS t ht)
  · rw [hv1 t,e1]
    ring
  rw [hv2 t,e2,scaled]
  ring

end DotCM.Fields
#check @DotCM.Fields.white_raw
#print axioms DotCM.Fields.white_raw
