import L14Increment.Extract

/- The arbitrary-layer version of the Gaussian recovery. The argument uses
Actual.WhiteLaw, Actual.DriverLimit and Actual.JointInput, with the atomic
variance estimate replaced by a direct ScaleBound for the chosen layers. -/
noncomputable section
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace SHEUnified.L14Increment
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H G : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {idx : Record} {A : Ω → ArrayR}


variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)]
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index}
    {E' : Type*} [MeasurableSpace E'] [MetricSpace E'] [SecondCountableTopology E'] [BorelSpace E']
    {r : E' → ℝ≥0 → ℝ → ℝ≥0} {Xn : ∀ n, Ωn n → E'} {Z : Ω → E'} {k : ℕ → ℕ}
    {Dn : ∀ n, Ωn n → ArrayR}

theorem white_layer_approx [F.IsComplete P] [F.IsRightContinuous]
    (L : ∀ n, Layer δ (k n)) (sc : ∀ n, ScaleBound δ (weight (L n)) 2 2) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (h : Admissible 2 γ)
    (hr : Coords r) (hx : ∀ n, represents (Pn n) r (Xn n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity δ)))
    (hz : represents P r Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : WhiteRecord W idx A) (hw : Gaussian.Multiplier W 1 (amplitude b γ v))
    (law : TendstoInDistribution (fun n ω => (Xn n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ApproxLaw Pn P Xn Z Dn A (fun n => pre (B n) (L n) b γ (u n)) hw.noise := by
  refine law_of_accurate (B:=B) (fun n => L n) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    sc hk b h hr hx hu hd law
    (fun N g hg => (hw.noise_adapted hg N).mono (F.le _) le_rfl) ?_
  intro N g hg ε he η hη
  obtain ⟨d,hd,h1,ht⟩ := white_small he hη
  exact ⟨d,hd,change_paths b γ g hr hz hv (Or.inr ⟨rfl,rfl⟩)
    (white_accurate b h hv hw ha hg N he h1 ht)⟩


end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.white_layer_approx
