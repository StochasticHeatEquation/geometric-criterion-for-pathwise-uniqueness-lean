import Unified.DotTakeover.V8SeparationAtTwo

/-!
Public V8 entry. The detection premise below has the local weak equations,
the completed field of the entire input, and the exact terminal observable.
The coupling conclusion has no conditional-variance or regularity premises.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified SheTheorem Unified.Couple
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal
namespace SHEUnified.OriginalSeparation
universe w d v
local notation "FM" => FiniteMeasure ℝ

/-- One realization of the admissible law in detection.tex.  White noise
uses all measurable noise sets and all null sets.  The marked branch uses
the completed field of counts on every measurable set of marked points. -/
def AdmissibleDetected (α γ : ℝ) (μ : FM) : Prop :=
  ∃ (S : Type d) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (X : Paths.Process S) (u : Paths.Field S),
    (α = 2 ∧ ∃ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u ∧
      0 < ∫ ω, condVar
        ((⨆ A, MeasurableSpace.comap (W.value A) inferInstance) ⊔
          MeasurableSpace.generateFrom {B : Set S | P B = 0})
        (fun ω => Real.arctan ((X 2 ω).mass : ℝ)) P ω ∂P) ∨
    (∃ a : Stable.Index, α = a.val ∧ ∃ N : Stable.MarkedPRM a P F,
      Stable.LocalWeakSolution N γ μ X u ∧
      0 < ∫ ω, condVar
        (augment P (⨆ B : {B : Set Stable.Point // MeasurableSet B},
          MeasurableSpace.comap (fun ω => N.N ω B.val) inferInstance))
        (fun ω => Real.arctan ((X 2 ω).mass : ℝ)) P ω ∂P)

theorem detected_iff {α γ : ℝ} {μ : FM} (hm : μ ≠ 0) :
    AdmissibleDetected.{d} α γ μ ↔ DetectedAt.{d} α γ μ := by
  constructor
  · rintro ⟨S,m,P,ip,F,rc,fc,X,u,alt⟩
    rcases alt with ⟨e,W,s,pos⟩ | ⟨a,e,N,s,pos⟩
    · exact Or.inl ⟨e,S,m,P,ip,F,rc,fc,W,X,u,(gaussian_iff hm).mpr s,pos⟩
    · exact Or.inr ⟨a,e,S,m,P,ip,F,rc,fc,N,X,u,(stable_iff hm).mpr s,pos⟩
  · rintro (⟨e,S,m,P,ip,F,rc,fc,W,X,u,s,pos⟩ | ⟨a,e,S,m,P,ip,F,rc,fc,N,X,u,s,pos⟩)
    · exact ⟨S,m,P,ip,F,rc,fc,X,u,Or.inl ⟨e,W,s.weakSolution,pos⟩⟩
    · exact ⟨S,m,P,ip,F,rc,fc,X,u,Or.inr ⟨a,e,N,s.weakSolution,pos⟩⟩

/-- Detection as stated in V8. The return and boundary hypotheses have one
and the same exponent.  The open interval restriction is needed only in
the target separation statement. -/
def DetectionV8 : Prop :=
  ∀ α γ : ℝ, 1 < α → α ≤ 2 → 1/α ≤ γ → γ < 1 →
    ∀ ρ : ℝ, BoundaryFive.SomeReturn.{w} α γ ρ →
      BoundaryFive.BoundaryExponent.{w} α γ ρ →
      (3-α)/(2*(α-α*γ)) + ρ < 1 →
      ∀ μ : FM, μ ≠ 0 → AdmissibleDetected.{d} α γ μ

def SeparationV8 : Prop :=
  ∀ α γ : ℝ, 1 < α → α ≤ 2 → 1/α ≤ γ → γ < 1 →
    ∀ ρ : ℝ, ρ ∈ Ioo (0:ℝ) (1/2) → BoundaryFive.SomeReturn.{w} α γ ρ →
      BoundaryFive.BoundaryExponent.{w} α γ ρ →
      (3-α)/(2*(α-α*γ)) + ρ < 1 →
      ∀ μ : FM, μ ≠ 0 → AtTwo.{v} α γ μ

theorem detection_v8 (h : DetectionV8.{w,d}) (α γ : ℝ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : Detection.{w,d} α γ := by
  intro ρ e hs μ hm
  exact (detected_iff hm).mp (h α γ ha.1 ha.2 hg.1 hg.2 ρ e.2.1 e.2.2 hs μ hm)

/-- One original prerequisite. No spectral witness is an additional input. -/
theorem separation_v8 (det : DetectionV8.{w,d}) : SeparationV8.{w,v} := by
  intro α γ ha hu hg ht ρ hr ret bd hs
  exact separation ⟨ha,hu⟩ ⟨hg,ht⟩ (detection_v8 det α γ ⟨ha,hu⟩ ⟨hg,ht⟩)
    hr ret bd hs

end SHEUnified.OriginalSeparation
