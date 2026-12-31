import L14Increment.GaussianLimit

/- The arbitrary-layer version of the Gaussian recovery. The argument uses
Actual.WhiteLaw, Actual.DriverLimit and Actual.JointInput, with the atomic
variance estimate replaced by a direct ScaleBound for the chosen layers. -/
noncomputable section
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace SHEUnified.L14Increment
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open PathSpace Driven
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {v : Paths.Field Ω}
    {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}

theorem white_layer_from_joint (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (L : ∀ n, Layer δ (k n)) (sc : ∀ n, ScaleBound δ (weight (L n)) 2 2)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (L n) μ b (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Recovered P F 2 μ v hw.noise := by
  have h := white_range hg hg'
  exact white_layer_limit L sc hk b hg hg' coords
    (fun n => stage_rep (B n) (L n) μ b (hp n) h)
    (fun n => stage_pred (B n) (L n) μ b (hp n) h) B
    (fun n => raw_record (B n) (L n))
    (fun n => stage_weak (B n) (L n) μ b (hp n) h)
    (limit_rep hv hl) hv (white_record W) law

theorem white_layer_solution (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (L : ∀ n, Layer δ (k n)) (sc : ∀ n, ScaleBound δ (weight (L n)) 2 2)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (L n) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) :
    ∃ Y : Paths.Process Ω, Gaussian.WeakSolution W γ μ Y v := by
  obtain ⟨hw,hr⟩ := white_layer_from_joint W B μ L sc hp hk .power hg hg' hv hl law
  obtain ⟨Y,hY,_⟩ := gaussian_power (h:=hw) hg hg' hv hl hr.1
  exact ⟨Y,hY⟩


end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.white_layer_from_joint
#print axioms SHEUnified.L14Increment.white_layer_solution
