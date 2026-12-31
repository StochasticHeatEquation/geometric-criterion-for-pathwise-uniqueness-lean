import L14Increment.GaussianApprox

/- The arbitrary-layer version of the Gaussian recovery. The argument uses
Actual.WhiteLaw, Actual.DriverLimit and Actual.JointInput, with the atomic
variance estimate replaced by a direct ScaleBound for the chosen layers. -/
noncomputable section
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace SHEUnified.L14Increment
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open scoped CompactlySupported
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {v : Paths.Field Ω}
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E} {idx : Record}
    {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {k : ℕ → ℕ} {a γ : ℝ}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index} {B : ∀ n, MarkedPRM δ (Pn n) (Fn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}
variable {α : Index} {D : MarkedPRM α P F} {W : WhiteNoise P F}

/-- Gaussian limit. The stochastic integral and the limiting weak identity
are outputs. Only the pair of field and raw observations converges by hypothesis. -/
theorem white_layer_limit (L : ∀ n, Layer δ (k n)) (sc : ∀ n, ScaleBound δ (weight (L n)) 2 2) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity δ)))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity δ)) b γ (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : WhiteRecord W idx A)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Recovered P F 2 μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num, le_rfl,hg,hg'⟩
  obtain ⟨hw,hi⟩ := realized_white W b hg hg' hv (represented_local hr hz hv)
  exact ⟨hw,recover_limit (fun n => L n) hk b h hr hx hu hz hv eq hi
    (white_layer_approx L sc hk b h hr hx hu B hd hz hv ha hw law)⟩


end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.white_layer_limit
