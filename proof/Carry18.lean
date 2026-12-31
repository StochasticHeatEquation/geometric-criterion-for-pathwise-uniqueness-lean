import Project18
import Distribution18

noncomputable section
namespace L18Finite
open MeasureTheory ProbabilityTheory Set
open Unified.Theory06 Unified.Theory07
open Unified.DotTakeover.StoppedShapeAll
open Gen Gen.Par Gen.Par.Physical
open L29Shape (Quotients asFun functional)
open scoped NNReal ENNReal
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

def ClosedShape (P : Gen.Par) (A : Suite) (q : Fin 8 → ℝ → ℝ) :=
  ∀ v, UnitPt v → ∀ n, Density n → Integrable (fun t => n t*t^2) →
    0 ≤ P.RB A.J v ∧ 0 < min (P.RB A.S v) (P.RB (A.S+A.W) v) ∧
    (1-P.β)*functional P.α P.j n A.S A.B A.F A.J A.W q v ≤ -(1/2^28)

def ClosedMargin (P : Gen.Par) (A : Suite) (q : Fin 8 → ℝ → ℝ) :=
  ∀ n, Gen.Par.regular n → ∀ v ∈ Icc (0:ℝ) 1,
    (1-P.β)*extended P A (stats (ac n) (P.mu n) n) q (shiftRate P) v ≤ -(1/2^28)

theorem margin_transport {P : Gen.Par} {A : Suite} {q : Fin 8 → ℝ → ℝ}
    (h : ClosedShape P A q) : ClosedMargin P A q := by
  intro n hn v hv
  obtain ⟨h₁,h₂⟩ := density hn
  have hneg := (h v hv n h₁ h₂).2.2
  rw [functional_eq P A q hn.1 hn.2.1 v] at hneg
  exact hneg

def PhysicalConclusion (P : Gen.Par) (s b f j w : Polynomial ℝ) : Prop :=
  ∀ {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω} {γ : ℝ}
    {μ : Measure Ω} {ν : FiniteMeasure ℝ} [IsProbabilityMeasure μ]
    [F.IsRightContinuous] [F.IsComplete μ] (S : PowerData μ F γ ν X u),
    P.α = alpha S → P.j = alpha S*γ →
      TestDistribution P μ X s j w b f (shiftRate P)

/-- One choice of all five polynomials and eight continuous extensions,
    made before any density, solution, or compact test is supplied. -/
def ShapeAndDrift (P : Gen.Par) : Prop :=
  ∃ (s b f j w : Polynomial ℝ) (q : Fin 8 → ℝ → ℝ) (hj : j.eval 0 = 0),
    s.natDegree ≤ 17 ∧ b.natDegree ≤ 17 ∧ f.natDegree ≤ 17 ∧
    j.natDegree ≤ 17 ∧ w.natDegree ≤ 17 ∧
    Quotients (asFun s) (asFun b) (asFun j) (asFun w) q ∧
    ClosedShape P (suiteOf s j w b f hj) q ∧
    ClosedMargin P (suiteOf s j w b f hj) q ∧
    UniformValues P s j w b f ∧ PhysicalConclusion P s b f j w

theorem carry (P : Gen.Par) (h : L29Shape.ShapeStatement P.α P.j) :
    ShapeAndDrift P := by
  obtain ⟨s,b,f,j,w,q,ds,db,df,dj,dw,hj,hq,hmain⟩ := h
  let A := suiteOf s j w b f hj
  have hc : ClosedShape P A q := by
    intro v hv n hn hm
    have h0 := hmain v hv n hn hm
    have er : L29Shape.transform (2*((3-P.α)/(2*(P.α-P.j)))+1)⁻¹ (P.j-1) = P.RB := by
      rw [← P.ke]
      exact funext (transform_eq P)
    rw [er] at h0
    exact h0
  have he := margin_transport hc
  refine ⟨s,b,f,j,w,q,hj,ds,db,df,dj,dw,hq,hc,he,original_bounds P s j w b f hj,?_⟩
  intro Ω M F X u γ μ ν pi rc co S pa pj
  refine (certificate_drift_extended P s j w b f hj S pa pj (shiftRate P) q hq ?_).2
  intro n hn v hv
  have lt : 0 < 1-P.β := by linarith [P.beta.2]
  exact nonpos_of_mul_nonpos_right ((he n hn v hv).trans (by norm_num)) lt

theorem shape_by_dual (dual : L29Shape.DualStatement) (P : Gen.Par) :
    L29Shape.ShapeStatement P.α P.j :=
  L29Shape.certificate_shape dual P.a1 P.a2 P.j1 P.j2
    (P.ke ▸ P.k0) (P.ke ▸ P.k1)

theorem downstream (record : Nonempty JointRecord) (P : Gen.Par) : ShapeAndDrift P :=
  carry P (shape_by_dual (original_dual record) P)

theorem downstream_joint (record : Nonempty L29Dual.JointRecord) (P : Gen.Par) :
    ShapeAndDrift P :=
  downstream (record.map ofJoint) P

#print axioms margin_transport
#print axioms carry
#print axioms shape_by_dual
#print axioms downstream
#print axioms downstream_joint
end L18Finite
