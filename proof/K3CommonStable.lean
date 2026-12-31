import K3ActualStable
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Unified.Stable
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}


open Unified.Gaussian Unified.Theory10 Group13.Band
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}


theorem common_tested (D : MarkedPRM a P F) (b d : ℝ≥0) (hd : 0 < d)
    (sf : HasCompactSupport (⇑f)) (nf : ∀ y, 0 ≤ f y) :
    let B := remove a b d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    (∀ w, 0 ≤ L D B w) ∧ Measurable[F (b+d)] (L D B) ∧
    (∀ E : Set Ω, MeasurableSet[F b] E →
      (∫ w in E, L D B w ∂P) = P.real E ∧
      (∫ w in E, (L D B w)^2 ∂P) = Real.exp ((intensity a).real B.carrier) * P.real E) ∧
    P.withDensity (fun w => ENNReal.ofReal (L D B w)) = Q ∧
    (usual F Q).IsComplete (completedLaw Q) ∧ (usual F Q).IsRightContinuous ∧
    (complete_driver D B).N = D.N ∧
    ∀ (ν : Fin 2 → FiniteMeasure ℝ) (Y : Fin 2 → Paths.Process Ω) (v : Fin 2 → Paths.Field Ω),
      (∀ i, LocalSolution D γ (ν i) (Y i) (v i)) →
      ∀ φ : ℝ → ℝ, IsTest φ →
      ∃ J : Fin 2 → ℝ≥0 → Ω → ℝ,
        (∀ i, (complete_driver D B).Integral (fun z => markField γ (v i) φ z.1 z.2) (J i)) ∧
        ∀ᵐ w ∂Q, ∀ i, ∀ t : ℝ≥0, pair (Y i t w) φ = pair (ν i) φ +
          (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift (Y i) φ w s) + J i t w -
          ∫ q in {p : ℝ≥0 × ℝ | p.1 ≤ t}, (f q.2 / (d:ℝ)) •
            coefficientAt γ (v i) φ w q ∂base b d := by
  intro B Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  refine ⟨?_,adapted D B (fun _ h => h.1.2),fun _ h => moments D B (fun _ hp => hp.1.1) h,
    change D B,usual_complete F Q,inferInstance,rfl,?_⟩
  · intro w
    by_cases h : w ∈ quiet D B <;> simp [L,h,(Real.exp_pos _).le]
  intro ν Y v sol φ hφ
  choose J hj he using fun i => tested (sol i) b d hd sf nf hφ
  exact ⟨J,hj,ae_all_iff.mpr he⟩
#print axioms common_tested
end SHEUnified.K3.Cut