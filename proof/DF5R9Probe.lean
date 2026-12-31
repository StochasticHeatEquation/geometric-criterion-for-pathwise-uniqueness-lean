import DF5R7Point
import Unified.DotTakeover.QuantZoom.L16

/-! Identify the exponent using the same Dirac probe at every scale, including one. -/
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

theorem common_probe (c : SHEUnified.Group12.Common K k b ρ Φ) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ probeTwoSided K k ρ l u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨l,u,hl,hu,bd⟩,_⟩ := c
  refine ⟨l,u,hl,hu,?_⟩
  intro h ht hb
  rw [dirac_probe_eq]
  exact bd h ⟨ht,hb⟩

theorem paper_dirac (q : PaperWitness.{z} α γ K ρ Φ G) :
    diracRate K (Physical.powerIndex α γ) ρ := by
  obtain ⟨_,_,hl,_,bounds⟩ := common_probe (paper_common q)
  exact dirac_of_spectral hl bounds

theorem white_paper_iff (hg : 1/2 ≤ γ ∧ γ < 1) (q : PaperWitness.{z} 2 γ K ρ Φ G) :
    WhiteReturn.{w} γ σ ↔ σ = ρ := by
  rw [white_iff_dirac.{w,z} hg,q.2.1 _ (Physical.white_actual_law.{z} hg)]
  exact ⟨fun h => dirac_unique h (paper_dirac q),fun e => e.symm ▸ paper_dirac q⟩

theorem jump_paper_iff (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) :
    JumpReturn.{w} a γ σ ↔ σ = ρ := by
  rw [jump_iff_dirac.{w,z} a hg,q.2.1 _ (Physical.jump_actual_law.{z} (a:=a) hg)]
  exact ⟨fun h => dirac_unique h (paper_dirac q),fun e => e.symm ▸ paper_dirac q⟩

theorem paper_unique_exponent (q : PaperWitness.{z} α γ K ρ Φ G)
    {J : Physical.Law} {H : FiniteMeasure ℝ → ℝ} {U : Measure ℝ → ℝ}
    (d : PaperWitness.{r} α γ J σ H U) :
    K = J ∧ ρ = σ := by
  have eq : K = J := by
    rcases q.1 with ⟨hg,rfl,_,_⟩ | ⟨a,hg,rfl,_,_⟩
    · exact (q.2.1 _ (Physical.white_actual_law.{z} hg)).symm.trans
        ((Theory15.white_universe.{z,r} hg).trans (d.2.1 _ (Physical.white_actual_law.{r} hg)))
    · exact (q.2.1 _ (Physical.jump_actual_law.{z} (a:=a) hg)).symm.trans
        ((Theory15.jump_universe.{z,r} (b:=a) hg).trans
          (d.2.1 _ (Physical.jump_actual_law.{r} (a:=a) hg)))
  refine ⟨eq,?_⟩
  have h := paper_dirac q
  rw [eq] at h
  exact dirac_unique h (paper_dirac d)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.common_probe
#print axioms CriticalGeometry.DF5.common_probe
#check @CriticalGeometry.DF5.paper_dirac
#print axioms CriticalGeometry.DF5.paper_dirac
#check @CriticalGeometry.DF5.white_paper_iff
#print axioms CriticalGeometry.DF5.white_paper_iff
#check @CriticalGeometry.DF5.jump_paper_iff
#print axioms CriticalGeometry.DF5.jump_paper_iff
#check @CriticalGeometry.DF5.paper_unique_exponent
#print axioms CriticalGeometry.DF5.paper_unique_exponent
