import Unified.DotTakeover.BoxReturnRadius
import Unified.DotTakeover.ShortRatios.ZoomBridge.ShortAll
import Unified.Local17.KernelProjection

/-!
The return probability in the given admissible filtration.  The same
constants work for every deterministic restart, on every solution space,
for the Gaussian and marked stable original equations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v w
variable {K : Law} {α γ ρ : ℝ} {F : FM → ℝ}

/-- The physical event uses the lag 1-b and the centered zoom at scale b. -/
def returns {Ω : Type*} (X : Paths.Process Ω) (k b L : ℝ) (R : ℝ≥0) : Set Ω :=
  {ω | focus b k 0 (X (R+(1-b).toNNReal) ω) ∈ Kbox L}

section
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsRightContinuous] [G.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {i : Option Stable.Index}

theorem weak_adapted (sol : orderedWeak i γ P G μ X) : Adapted G X := by
  cases i with
  | none =>
    obtain ⟨_,_,h⟩ := sol
    exact h.paths.adapted
  | some δ =>
    obtain ⟨_,_,h⟩ := sol
    exact h.paths.adapted

theorem conditional_read (a : actualLaw.{v} K α γ)
    (hi : α = orderedAlpha i) (sol : orderedWeak i γ P G μ X)
    (b L : ℝ) (R : ℝ≥0) :
    P[(returns X (powerIndex α γ) b L R).indicator (fun _ => (1:ℝ)) | G R] =ᵐ[P]
      fun ω => readQ K focus (powerIndex α γ) b ((Kbox L).indicator fun _ => (1:ℝ)) (X R ω) := by
  have fam : SHEUnified.ZoomBridge.OriginalFamily.{w} K α γ :=
    SHEUnified.ZoomBridge.original_family (SHEUnified.ZoomAccess.actual_range a).2
      (fun _ t => SHEUnified.ZoomAccess.actual_same t a)
  have ad := weak_adapted sol
  have tr : Shift.Transition P G X (1-b).toNNReal (K (1-b).toNNReal) :=
    (fam i hi sol).1 (1-b).toNNReal
  let f := (Kbox L).indicator (fun _ => (1:ℝ)) ∘ focus b (powerIndex α γ) 0
  have mf : Measurable f :=
    (measurable_const.indicator (Kbox_meas L)).comp (focus_meas _ _ _)
  have eq : (returns X (powerIndex α γ) b L R).indicator (fun _ => (1:ℝ)) =
      fun ω => f (X (R+(1-b).toNNReal) ω) := by
    funext ω
    by_cases h : focus b (powerIndex α γ) 0 (X (R+(1-b).toNNReal) ω) ∈ Kbox L
    · exact (indicator_of_mem (show ω ∈ returns X (powerIndex α γ) b L R from h) _).trans
        (indicator_of_mem h (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem (show ω ∉ returns X (powerIndex α γ) b L R from h) _).trans
        (indicator_of_notMem h (fun _ => (1:ℝ))).symm
  have mr : MeasurableSet (returns X (powerIndex α γ) b L R) :=
    ((focus_meas _ _ _).comp (ad (R+(1-b).toNNReal) |>.mono (G.le _) le_rfl)) (Kbox_meas L)
  have int : Integrable (fun ω => f (X (R+(1-b).toNNReal) ω)) P := by
    rw [← eq]
    exact (integrable_const _).indicator mr
  rw [eq]
  exact Bands.kernelProjection (s:=R) ad tr mf int

end

/-- Original infimum and conditional probabilities, with constants preceding
the scale, start, ambient filtration, solution and restart. -/
theorem box_return_conditional (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (tail : Tail F)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      cA * b^ρ ≤ sInf ((fun μ => readQ K focus (powerIndex α γ) b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) ∧
      ∀ (i : Option Stable.Index), α = orderedAlpha i →
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : Filtration ℝ≥0 m} [G.IsRightContinuous] [G.IsComplete P]
        {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P G μ X → ∀ R : ℝ≥0,
        ∀ᵐ ω ∂P.restrict {ω | X R ω ∈ Kbox A},
          cA * b^ρ ≤ P[(returns X (powerIndex α γ) b L R).indicator (fun _ => (1:ℝ)) | G R] ω := by
  obtain ⟨L,c,hL,hc,lo⟩ := pointwise a s tail hA ne
  refine ⟨L,c,hA.trans_le hL,hc,fun b hb => ⟨le_csInf (ne.image _) ?_,?_⟩⟩
  · rintro _ ⟨μ,hμ,rfl⟩
    exact lo b hb μ hμ
  intro i hi Ω m P pr G rc cp μ X sol R
  have ma : MeasurableSet {ω | X R ω ∈ Kbox A} :=
    (show Measurable (X R) from (weak_adapted sol).measurable) (Kbox_meas A)
  filter_upwards [ae_restrict_mem ma,ae_restrict_of_ae (conditional_read a hi sol b L R)]
    with ω hω eq
  rw [eq]
  exact lo b hb _ hω

end Unified.DotTakeover.BoxReturnOriginal
