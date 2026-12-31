import DotL11LocalZero
import L14Increment.ActualGap

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5.Original
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 2000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
universe w z
variable {K : Physical.Law} {α γ ρ k h s x ε C : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ ν : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def WeakWhiteEstimate (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (W : WhiteNoise P F), Gaussian.WeakSolution W γ μ X u → Gaussian.WeakSolution W γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling 2 γ) ρ ε C

def WeakJumpEstimate (a : Stable.Index) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (D : Stable.MarkedPRM a P F), Stable.LocalWeakSolution D γ μ X u →
      Stable.LocalWeakSolution D γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling a.val γ) ρ ε C

/-- The same physical law and witness work for every ε and every pair. -/
theorem weak_actual_white (hg : 1/2 ≤ γ ∧ γ < 1) :
    ∃ (K : Physical.Law) (ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{z} 2 γ K ρ Φ G ∧ WeakWhiteEstimate.{w} γ ρ Φ := by
  obtain ⟨K,ρ,Φ,G,q,_⟩ := SHEUnified.L14Increment.strict_spectrum.{z}
    (α := 2) (by constructor <;> norm_num) hg
  exact ⟨K,ρ,Φ,G,q,fun _ he => weak_local_error_white.{w,z} hg q he⟩

theorem weak_actual_jump (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    ∃ (K : Physical.Law) (ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{z} a.val γ K ρ Φ G ∧ WeakJumpEstimate.{w} a γ ρ Φ := by
  obtain ⟨K,ρ,Φ,G,q,_⟩ := SHEUnified.L14Increment.strict_spectrum.{z}
    (α := a.val) ⟨a.property.1,a.property.2.le⟩ hg
  exact ⟨K,ρ,Φ,G,q,fun _ he => weak_local_error_jump.{w,z} a hg q he⟩

theorem weak_actual_all (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Physical.Law) (ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{z} α γ K ρ Φ G ∧
      (α = 2 → WeakWhiteEstimate.{w} γ ρ Φ) ∧
      (∀ a : Stable.Index, α = a.val → WeakJumpEstimate.{w} a γ ρ Φ) := by
  obtain ⟨K,ρ,Φ,G,q,_⟩ := SHEUnified.L14Increment.strict_spectrum.{z} ha hg
  refine ⟨K,ρ,Φ,G,q,?_,?_⟩
  · intro h ε he
    subst α
    exact weak_local_error_white.{w,z} hg q he
  · intro a h ε he
    subst α
    exact weak_local_error_jump.{w,z} a hg q he

end CriticalGeometry.DF5.Original
end
