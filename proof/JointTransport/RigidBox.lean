import JointTransport.RigidOriginal
import JointTransport.BoxBridge

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc)
open SHEClosed.Actual

universe v

attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L ρ t : ℝ} {Φ : FM → ℝ}

/-- The two spectral inputs refer to one and the same eigenfunction.
The single-solution compactness input is discharged for all pairs. -/
theorem rigid_actual_box (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (abs : fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a)) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_from_marginals hg e a hl ht (fun _ hs => box_marginals_actual i γ hl hs) abs

theorem rigid_actual_box_of_spectral (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (hb : positiveBoxes Φ)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (abs : fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a)) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n => slabMean t I (w n)) atTop (𝓝 0) :=
  rigid_actual_box hg (spectral_of_actual_witness hr hm hw hb he) a hl ht abs

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.rigid_actual_box
#print axioms Unified.JointTransport.Rigidity.rigid_actual_box
#check @Unified.JointTransport.Rigidity.rigid_actual_box_of_spectral
#print axioms Unified.JointTransport.Rigidity.rigid_actual_box_of_spectral
