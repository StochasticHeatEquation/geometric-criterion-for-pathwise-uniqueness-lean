import DF5R9Local

/-! Integrate over all physical weak solutions and identify the threshold exponent. Equality is retained. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17 Unified.Local19 Unified.JointTransport
open Unified.QuantZoom
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 1900
set_option maxHeartbeats 1700000
universe w z r
variable {K : Physical.Law} {α γ ρ σ k b : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem white_integrated_paper (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) : WhiteIntegrated.{w} γ ρ := by
  obtain ⟨e,width⟩ := l16_white q hg
  exact white_integrated_local hg e width (white_local_paper hg q)

theorem jump_integrated_paper (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) : JumpIntegrated.{w} a γ ρ := by
  obtain ⟨e,width⟩ := l16_jump (δ:=a) q hg
  exact jump_integrated_local a hg e width (jump_local_paper a hg q)

theorem white_critical_paper (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_critical_integrated (white_integrated_paper hg q) rate

theorem jump_critical_paper (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_critical_integrated a (jump_integrated_paper a hg q) rate

theorem white_critical_physical (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) (ret : WhiteReturn.{r} γ σ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + σ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  rw [(white_paper_iff hg q).mp ret] at rate
  exact white_critical_paper hg q rate

theorem jump_critical_physical (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) (ret : JumpReturn.{r} a γ σ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + σ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  rw [(jump_paper_iff a hg q).mp ret] at rate
  exact jump_critical_paper a hg q rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_integrated_paper
#print axioms CriticalGeometry.DF5.white_integrated_paper
#check @CriticalGeometry.DF5.jump_integrated_paper
#print axioms CriticalGeometry.DF5.jump_integrated_paper
#check @CriticalGeometry.DF5.white_critical_paper
#print axioms CriticalGeometry.DF5.white_critical_paper
#check @CriticalGeometry.DF5.jump_critical_paper
#print axioms CriticalGeometry.DF5.jump_critical_paper
#check @CriticalGeometry.DF5.white_critical_physical
#print axioms CriticalGeometry.DF5.white_critical_physical
#check @CriticalGeometry.DF5.jump_critical_physical
#print axioms CriticalGeometry.DF5.jump_critical_physical
