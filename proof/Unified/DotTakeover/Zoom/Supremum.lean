import Unified.DotTakeover.Zoom.ScaleOriginal

noncomputable section
open MeasureTheory Set Filter Unified
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom

/-- Unbounded paths are allowed in the equivalence. The extended supremum
    is finite whenever the paper's finite threshold is met. -/
theorem success_sup_iff {Ω : Type*} (X : Paths.Process Ω) {b K : ℝ} (hb : 0 < b)
    (hK : 0 < K) (k L c q t x : ℝ) (i : ℕ) (z : Ω) :
    z ∈ success X b k L K c q t x i ↔
    z ∈ level X b k L t x (i+1) ∧ ∀ n ≤ i,
      (⨆ v ∈ Icc (t-b^i) (t-b^(i+1)), ENNReal.ofReal
        (|read X (b^n) k t x v z - read X (b^n) k t x (t-b^i) z| /
        (1 + read X (b^n) k t x (t-b^i) z))) ≤
        ENNReal.ofReal (K*b^(c*((i-n:ℕ):ℝ)/(2*q))) := by
  simp only [success,mem_inter_iff,mem_ofPred_eq,iSup_le_iff]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun n hn v hv => ENNReal.ofReal_le_ofReal (h' n hn v hv)⟩
  rintro ⟨h,h'⟩
  refine ⟨h,fun n hn v hv => ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h' n hn v hv)

end Unified.DotTakeover.Zoom
