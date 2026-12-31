import RigidClosure.AmbientIdentity
import RigidClosure.ChartModulus

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}

open SHEClosed.Actual

/-- Ambient L¹ and heat-coordinate absorption, pulled back to the
actual common-noise pairs with no fixed representatives of densities. -/
theorem rigid_of_ambient (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (ext : Extends Φ G) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (abs : ambientIdentity.{v} i γ (powerIndex (orderedAlpha i) γ) Φ G) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_common_noise hg e ext hl ht (abs.to_fixed ht).to_absorbed
    (compactSlices_of_marginals hg ht (fun _ hs => box_marginals_actual i γ hl hs))

theorem rigid_of_test_smoothing (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (hb : b ∈ Ioc (0:ℝ) 1)
    (sm : testSmoothing (transition (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) θ)
    (hs : 0 ≤ S) (h : spectralHolder Φ S θ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (abs : ambientIdentity.{v} i γ (powerIndex (orderedAlpha i) γ) Φ
      (chartValue (e.charts (e.test_control hb sm hs h)))) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_of_ambient hg e (chartValue_extends e _) hl ht abs

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.rigid_of_ambient
#print axioms Unified.JointTransport.Rigidity.rigid_of_ambient
#check @Unified.JointTransport.Rigidity.rigid_of_test_smoothing
#print axioms Unified.JointTransport.Rigidity.rigid_of_test_smoothing
