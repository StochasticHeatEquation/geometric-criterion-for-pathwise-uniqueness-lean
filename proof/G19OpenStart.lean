import G19Critical
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


open Unified.Local17.Physical
variable {Z : Paths.Process Ω} {z : Paths.Field Ω}

theorem marked_open_start (a : Stable.Index) (h : 1/a.val ≤ γ ∧ γ < 1) (μ : FiniteMeasure ℝ) :
    ∃ (Λ : Type) (l : MeasurableSpace Λ) (R : Measure Λ)
      (_ : IsProbabilityMeasure R) (H : Filtration ℝ≥0 l) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (D B : MarkedPRM a R H) (X : Paths.Process Λ) (x : Paths.Field Λ),
      markedPair D B ∧ LocalWeakSolution D γ μ X x := by
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,X,v,hx,_⟩ := Series.stable_ordered_power
    (fun _ : Unit => μ) a h.1 h.2
  obtain ⟨D',B,p,_,_,_,_,hu⟩ := marked_start (hx ()).1
  exact ⟨Twice R,inferInstance,twice R,inferInstance,productF R H,inferInstance,inferInstance,D',B,_,_,p,hu⟩

theorem white_open_start (h : 1/(2:ℝ) ≤ γ ∧ γ < 1) (μ : FiniteMeasure ℝ) :
    ∃ (Λ : Type) (l : MeasurableSpace Λ) (R : Measure Λ)
      (_ : IsProbabilityMeasure R) (H : Filtration ℝ≥0 l) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (W B : WhiteNoise R H) (X : Paths.Process Λ) (x : Paths.Field Λ),
      whitePair W B ∧ Gaussian.WeakSolution W γ μ X x := by
  obtain ⟨Λ,l,R,hR,H,hc,hr,W,X,v,hx,_⟩ := Series.gaussian_ordered_power
    (fun _ : Unit => μ) h.1 h.2
  obtain ⟨W',B,p,_,_,hu⟩ := white_start (hx ()).1
  exact ⟨Twice R,inferInstance,twice R,inferInstance,productF R H,inferInstance,inferInstance,W',B,_,_,p,hu⟩

theorem white_critical_seeds (μ δ : FiniteMeasure ℝ) :
    ∃ (Λ : Type) (l : MeasurableSpace Λ) (R : Measure Λ)
      (_ : IsProbabilityMeasure R) (H : Filtration ℝ≥0 l) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (W B : WhiteNoise R H) (X V : Paths.Process Λ) (x z : Paths.Field Λ),
      whitePair W B ∧ Gaussian.WeakSolution W (1/2) μ X x ∧
      Gaussian.WeakSolution B (1/2) δ V z ∧
      ∃ pg : Paths.PredictableField H.predictable (source 2 (1/2) x z),
        ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ V (source 2 (1/2) x z) pg f hf := by
  obtain ⟨Λ,l,R,hR,H,hc,hr,W,X,v,hx,_⟩ := Series.gaussian_ordered_power
    (fun i : Bool => if i then δ else μ) le_rfl (by norm_num)
  obtain ⟨W',B,e,g,p⟩ := white_copy W
  have hu : Gaussian.WeakSolution W (1/2) μ (X false) (v false) := (hx false).1
  have hz : Gaussian.WeakSolution W (1/2) δ (X true) (v true) := (hx true).1
  have lo := retained_white (first_retains R H) e hu
  have inc := retained_white (second_retains R H) g hz
  exact ⟨Twice R,inferInstance,twice R,inferInstance,productF R H,inferInstance,inferInstance,W',B,_,_,_,_,p,lo,inc,
    white_critical_increment lo inc⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.marked_open_start
#print axioms SHEUnified.Group19.Triangle.marked_open_start
#check @SHEUnified.Group19.Triangle.white_open_start
#print axioms SHEUnified.Group19.Triangle.white_open_start
#check @SHEUnified.Group19.Triangle.white_critical_seeds
#print axioms SHEUnified.Group19.Triangle.white_critical_seeds

