import Unified.DotTakeover.V8SeparationL15

/-!
The uniform statement uses the original weak equations at both indices.
Only detection is needed to pass from a common exponent to separation.
-/
noncomputable section
open MeasureTheory Set Unified SheTheorem SHEClosed.Joint
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open L40
universe w d v
local notation "FM" => FiniteMeasure ℝ

/-- A detected admissible law with the actual branch of the noise. -/
def DetectedAt (α γ : ℝ) (μ : FM) : Prop :=
  (α = 2 ∧ DS5.Detection.WhiteDetection.{d} γ μ) ∨
  ∃ a : Stable.Index, α = a.val ∧ DS5.Detection.MarkDetection.{d} a γ μ

/-- The branch of the noise is inside the one usual filtration.  Both
processes use the same initial measure, index, power and driver. -/
def AtTwo (α γ : ℝ) (μ : FM) : Prop :=
  ∃ (S : Type v) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (X Y : Paths.Process S) (u v : Paths.Field S),
    ((α = 2 ∧ ∃ W : WhiteNoise P F,
        Gaussian.WeakSolution W γ μ X u ∧ Gaussian.WeakSolution W γ μ Y v) ∨
     (∃ a : Stable.Index, α = a.val ∧ ∃ N : Stable.MarkedPRM a P F,
        Stable.LocalWeakSolution N γ μ X u ∧ Stable.LocalWeakSolution N γ μ Y v)) ∧
    0 < P {ω | (X 2 ω).mass ≠ (Y 2 ω).mass}

def Detection (α γ : ℝ) : Prop :=
  ∀ ρ : ℝ, Common.{w} α γ ρ → scaling α γ + ρ < 1 →
    ∀ μ : FM, μ ≠ 0 → DetectedAt.{d} α γ μ

variable {α γ ρ : ℝ} {a : Stable.Index} {μ : FM}

theorem white_detection_iff : Detection.{w,d} 2 γ ↔ WhiteDetection.{w,d} γ := by
  constructor
  · intro det r e hs ν hn
    rcases det r (white_common.mpr e) hs ν hn with ⟨_,p⟩ | ⟨j,eq,_⟩
    · exact p
    · exact (j.property.2.ne eq.symm).elim
  · intro det r e hs ν hn
    exact Or.inl ⟨rfl,det r (white_common.mp e) hs ν hn⟩

theorem jump_detection_iff : Detection.{w,d} a.val γ ↔ JumpDetection.{w,d} a γ := by
  constructor
  · intro det r e hs ν hn
    rcases det r (jump_common.mpr e) hs ν hn with ⟨eq,_⟩ | ⟨j,eq,p⟩
    · exact (a.property.2.ne eq).elim
    · have ha : a = j := Subtype.ext eq
      subst j
      exact p
  · intro det r e hs ν hn
    exact Or.inr ⟨a,rfl,det r (jump_common.mp e) hs ν hn⟩

theorem white_at_two (sep : Couple.WhiteSeparation.{v} γ μ) : AtTwo.{v} 2 γ μ := by
  obtain ⟨S,m,P,ip,F,rc,fc,W,X,Y,u,y,hX,hY,hp⟩ := sep
  exact ⟨S,m,P,ip,F,rc,fc,X,Y,u,y,Or.inl ⟨rfl,W,hX.weakSolution,hY.weakSolution⟩,hp⟩

theorem jump_at_two (sep : Couple.JumpSeparation.{v} a γ μ) : AtTwo.{v} a.val γ μ := by
  obtain ⟨S,m,P,ip,F,rc,fc,N,X,Y,u,y,hX,hY,hp⟩ := sep
  exact ⟨S,m,P,ip,F,rc,fc,X,Y,u,y,Or.inr ⟨a,rfl,N,hX.weakSolution,hY.weakSolution⟩,hp⟩

/-- V8 separation-proof with an independent universe for the new space.
The strict inequality uses exactly the same exponent as both hypotheses. -/
theorem separation (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (det : Detection.{w,d} α γ) (hr : ρ ∈ Ioo (0:ℝ) (1/2))
    (ret : BoundaryFive.SomeReturn.{w} α γ ρ)
    (bd : BoundaryFive.BoundaryExponent.{w} α γ ρ)
    (hs : (3-α)/(2*(α-α*γ)) + ρ < 1) :
    ∀ μ : FM, μ ≠ 0 → AtTwo.{v} α γ μ := by
  have e : Common.{w} α γ ρ := ⟨hr,ret,bd⟩
  intro ν hn
  rcases ha.2.eq_or_lt with eq | lt
  · subst α
    exact white_at_two ((white.{w,d,v,0} hg (white_detection_iff.mp det)
      (white_common.mp e) hs).2 ν hn)
  · let j : Stable.Index := ⟨α,ha.1,lt⟩
    exact jump_at_two (a := j) ((jump.{w,d,v,0} (a := j) hg
      (jump_detection_iff.mp det) (jump_common.mp e) hs).2 ν hn)

end SHEUnified.OriginalSeparation
