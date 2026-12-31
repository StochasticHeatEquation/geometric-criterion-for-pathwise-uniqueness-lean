import K3BothTests
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Zoom
open White Cut Unified.Theory10 CriticalGeometry Unified.Theory06.Vague
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}


open Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
def commonW (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f)) (r δ : ℝ≥0) : Ω → ℝ :=
  Classical.choose (White.restart W f.continuous sf r δ)
theorem commonW_spec (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f)) (r δ : ℝ≥0) :
    let l := commonW W sf r δ
    (∀ w, 0 < l w) ∧ Measurable[F (r+δ)] l ∧
      ∀ E : Set Ω, MeasurableSet[F r] E →
        (∫ w in E, l w ∂P) = P.real E ∧
        (∫ w in E, l w ^ 2 ∂P) ≤ Real.exp (budget (-⇑f) 1 1 δ) * P.real E := by
  obtain ⟨a,b,c,_⟩ := Classical.choose_spec (White.restart W f.continuous sf r δ)
  exact ⟨a,b,c⟩
theorem commonN_spec {a : Index} (D : MarkedPRM a P F) (sf : HasCompactSupport (⇑f))
    (hf : ∀ x, 0 ≤ f x) (r δ : ℝ≥0) (hd : 0 < δ) :
    let V := shiftedD D r
    let B := remove a 0 δ hd f.continuous sf hf
    (∀ w, 0 ≤ L V B w) ∧ Measurable[F (r+δ)] (L V B) ∧
    (∀ E : Set Ω, MeasurableSet[F r] E →
      (∫ w in E, L V B w ∂P) = P.real E ∧
      (∫ w in E, (L V B w)^2 ∂P) = Real.exp ((Unified.Stable.intensity a).real B.carrier) * P.real E) ∧
    P.withDensity (fun w => ENNReal.ofReal (L V B w)) = P[|absent V B] := by
  intro V B
  obtain ⟨m,h,e,_⟩ := elapsed_pair (γ:=1) D r δ hd sf hf
  refine ⟨fun w => ?_,m,h,e⟩
  by_cases hw : w ∈ quiet V B <;> simp [L,hw,(Real.exp_pos _).le]
#print axioms commonW_spec
#print axioms commonN_spec
theorem commonN_tests {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (k : ℝ) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d → ∀ hd : 0 < δ,
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (r : ℝ≥0),
      let V := shiftedD D r
      let B := remove a 0 δ hd f.continuous sf hf
      let Q := P.withDensity (fun w => ENNReal.ofReal (L V B w))
      ∀ (g : Fin 2 → Ω → ℝ → ℝ)
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
    ∀ i, Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  filter_upwards [stable_tests hl hg' hf sf ha hc k cp sp he ht] with d h
  let b : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  intro δ hδ hd Ω m P _ F _ _ D r V B Q g μ X u sol mg ag
  unfold Q
  rw [(commonN_spec D sf hf r δ hd).2.2.2]
  exact h δ hδ hd P F D r b g μ X u sol mg ag
#print axioms commonN_tests
theorem commonW_tests (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (k : ℝ) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      ,
      let Q := law P (commonW W sf r δ)
      ∀ (g : Fin 2 → Ω → ℝ → ℝ) 
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
    ∀ i, Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  filter_upwards [white_tests hl hg' hf sf ha hc k cp sp he ht] with d h
  let b : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  intro δ hδ Ω m P _ F _ _ W r Q g μ X u sol mg ag
  obtain ⟨_,_,_,pr,hq,hp,comp,Z,hv⟩ := Classical.choose_spec (White.restart W f.continuous sf r δ)
  letI : IsProbabilityMeasure Q := pr
  letI : (White.later F r).IsComplete Q := comp
  exact h δ hδ P F W r Q Z hq hp hv b g μ X u sol mg ag
#print axioms commonW_tests
end SHEUnified.K3.Zoom