import Unified.AbsorbedSpectral.Records

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code)

variable {L ε : ℝ}

def difference (f : Chart L → ℝ) (p : Chart L × Chart L) := |f p.1-f p.2|
def coordDifference (j : ↥tests) (p : Chart L × Chart L) := |p.1.val j-p.2.val j|
def diffOpen (j : ↥tests × ℕ) : Set (Chart L × Chart L) :=
  {p | 1/((j.2:ℝ)+1) < coordDifference j.1 p}

theorem coordDifference_cont (j : ↥tests) :
    Continuous (coordDifference (L:=L) j) := by
  have hc : Continuous (fun a : Chart L => a.val j) := (continuous_apply j).comp continuous_subtype_val
  exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs

theorem diffOpen_open (j : ↥tests × ℕ) : IsOpen (diffOpen (L:=L) j) :=
  isOpen_lt continuous_const (coordDifference_cont j.1)

/-- The genuine compact vague chart makes a finite set of original
compactly supported tests sufficient for any desired spectral accuracy. -/
theorem chart_uniform_tests {f : Chart L → ℝ} (hf : Continuous f) (hε : 0 < ε) :
    ∃ J : Finset (↥tests × ℕ), ∀ p : Chart L × Chart L,
      (∀ j ∈ J, coordDifference j.1 p ≤ 1/((j.2:ℝ)+1)) →
      difference f p < ε := by
  classical
  let K := {p : Chart L × Chart L | ε ≤ difference f p}
  have hc : Continuous (difference f) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  have hK : IsCompact K := (isClosed_le continuous_const hc).isCompact
  have cover : K ⊆ ⋃ j : ↥tests × ℕ, diffOpen j := by
    intro p hp
    have hn : p.1 ≠ p.2 := by
      intro e
      have he : difference f p = 0 := by simp [difference,e]
      exact hε.not_ge (he ▸ hp)
    obtain ⟨j,hj⟩ : ∃ j : ↥tests, p.1.val j ≠ p.2.val j := by
      by_contra! e
      exact hn (Subtype.ext (funext e))
    have hd : 0 < coordDifference j p := abs_pos.mpr (sub_ne_zero.mpr hj)
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)).exists
    exact mem_iUnion.mpr ⟨(j,n),hn⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun j : ↥tests × ℕ => diffOpen j)
    diffOpen_open cover
  refine ⟨J,fun p hp => lt_of_not_ge ?_⟩
  intro hbad
  have h := hJ hbad
  simp only [mem_iUnion] at h
  obtain ⟨j,hj,hd⟩ := h
  exact (not_lt_of_ge (hp j hj)) hd

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.chart_uniform_tests
