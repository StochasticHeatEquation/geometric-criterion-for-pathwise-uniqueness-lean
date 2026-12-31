import JointTransport.FixedControl
import JointTransport.Slab
import JointTransport.SameMeasure

/- Scope gate for rigid-common-noise-proof, with the outstanding
one-solution tightness and fixed-control statements kept visible. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

def D (Φ : FM → ℝ) (k ρ t : ℝ) (w : Pair.{v} i γ L) :=
  Real.sqrt (Φ w.μ * Φ w.ν) -
    ∫ a, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) k 0 (w.X t.toNNReal a))) *
      ((1-t)^(-ρ) * Φ (focus (1-t) k 0 (w.U t.toNNReal a)))) ∂w.P

theorem D_eq (w : Pair.{v} i γ L) : D Φ k ρ t w = loss Φ k ρ t w := rfl

/-- This part uses neither density tightness nor any absorption identity. -/
theorem D_nonneg (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) (w : Pair.{v} i γ L) :
    0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w :=
  (rigid_martingale_pair_gap hg e hl ht w).1

/-- Original varying probability spaces, common driving noise within
each pair, no ordering of the starts or common mass bound. -/
theorem rigid_from_marginals (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (box : ∀ s ∈ Ioo (0:ℝ) 1, boxMarginals.{v} i γ L (powerIndex (orderedAlpha i) γ) s)
    (abs : fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a)) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_common_noise hg e (chartValue_extends e a) hl ht abs.to_absorbed
    (compactSlices_of_marginals hg ht box)

/-- Kernel-facing form, using the conclusions for the same normalized
spectral witness. No bound on the total mass of starts is introduced. -/
theorem rigid_from_kernel (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (hb : positiveBoxes Φ)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (box : ∀ s ∈ Ioo (0:ℝ) 1, kernelBox (orderedKernel.{v} i hg)
      L (powerIndex (orderedAlpha i) γ) s)
    (abs : fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a)) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n => slabMean t I (w n)) atTop (𝓝 0) :=
  rigid_from_marginals hg (spectral_of_actual_witness hr hm hw hb he) a hl ht
    (fun s hs => (box s hs).marginals hg) abs

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.D
#print axioms Unified.JointTransport.Rigidity.D
#check @Unified.JointTransport.Rigidity.D_eq
#print axioms Unified.JointTransport.Rigidity.D_eq
#check @Unified.JointTransport.Rigidity.D_nonneg
#print axioms Unified.JointTransport.Rigidity.D_nonneg
#check @Unified.JointTransport.Rigidity.rigid_from_marginals
#print axioms Unified.JointTransport.Rigidity.rigid_from_marginals
#check @Unified.JointTransport.Rigidity.rigid_from_kernel
#print axioms Unified.JointTransport.Rigidity.rigid_from_kernel
