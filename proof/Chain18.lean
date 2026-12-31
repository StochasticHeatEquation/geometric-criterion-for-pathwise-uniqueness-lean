import Canonical18

noncomputable section
open MeasureTheory ProbabilityTheory Set
open Unified.DotTakeover.StoppedShapeAll
open Gen Gen.Par Gen.Par.Physical
open L18Finite
open scoped NNReal ENNReal ContDiff
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

namespace Gen.Par.Physical

variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {γ : ℝ} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
    [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]

/-- Literal distribution statement with the continuous value of each
    quotient at zero and the original unrestricted replacement rate σ. -/
theorem certificate_drift_original_continuous (P : Gen.Par)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0)
    (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (_ds : s.natDegree ≤ 17) (_db : b.natDegree ≤ 17) (_df : f.natDegree ≤ 17)
    (_dj : j.natDegree ≤ 17) (_dw : w.natDegree ≤ 17)
    (sign : ∀ n : ℝ → ℝ, Measurable n → (∀ t, 0 ≤ n t) → IsProbabilityMeasure (ac n) →
      Integrable (fun t => n t^2) → Integrable (fun t => t^2*n t) →
      ∀ v ∈ Icc (0:ℝ) 1, extended P (suiteOf s j w b f hj) (stats (ac n) (P.mu n) n)
        (canonical (suiteOf s j w b f hj)) σ v ≤ 0) :
    UniformValues P s j w b f ∧
    ∀ p : TXH → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ q, 0 ≤ p q) → (∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) →
      (∫ y, (∫ t, expectation_form P μ X s j w b f σ p y t)
        ∂(volume : Measure ℝ).prod volume) ≤ 0 := by
  apply certificate_drift_extended P s j w b f hj S pa pj σ _ (canonical_ok _)
  rintro n ⟨hm,hp,hi,hl,h₂⟩
  exact sign n hm hp hi hl h₂

#print axioms certificate_drift_original_continuous
end Gen.Par.Physical

namespace L18Finite

/-- Shape, bounds and distribution use the same polynomials and the canonical
    extension. Parameters are chosen before the solution and test. -/
def Conclusion (P : Gen.Par) :=
  ∃ (s b f j w : Polynomial ℝ) (hj : j.eval 0 = 0),
    s.natDegree ≤ 17 ∧ b.natDegree ≤ 17 ∧ f.natDegree ≤ 17 ∧
    j.natDegree ≤ 17 ∧ w.natDegree ≤ 17 ∧
    (let A := suiteOf s j w b f hj
     ClosedShape P A (canonical A) ∧ ClosedMargin P A (canonical A)) ∧
    UniformValues P s j w b f ∧ PhysicalConclusion P s b f j w

theorem original_downstream (record : Nonempty JointRecord) (P : Gen.Par) :
    Conclusion P := by
  obtain ⟨s,b,f,j,w,q,hj,ds,db,df,dj,dw,hq,hc,hm,hu,hp⟩ := downstream record P
  rw [quotient_unique (suiteOf s j w b f hj) hq] at hc hm
  exact ⟨s,b,f,j,w,hj,ds,db,df,dj,dw,⟨hc,hm⟩,hu,hp⟩

theorem certificate_chain (record : Nonempty L29Dual.JointRecord) :
    L29Shape.DualStatement ∧
    (∀ α j : ℝ, 1 < α → α ≤ 2 → 1 ≤ j → j < 3*(α-1)/2 →
      Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j)) → (3-α)/(2*(α-j)) < 1 →
      L29Shape.ShapeStatement α j) ∧ (∀ P : Gen.Par, Conclusion P) := by
  have h := dual_of_instance record
  exact ⟨h,fun _ _ => L29Shape.certificate_shape h, original_downstream (record.map ofJoint)⟩

#print axioms original_downstream
#print axioms certificate_chain
end L18Finite
