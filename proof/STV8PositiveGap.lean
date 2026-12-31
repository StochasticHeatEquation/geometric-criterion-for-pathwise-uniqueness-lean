import STV8WhiteFree
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered DS5.Gate09
open G23.JointLaw (Space)
open DotCM.Canon
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
  Space.m Space.prob Space.complete Space.rc
universe w t
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 650
variable {k β L b c C h q H K A d p₀ ξ ξ₀ R γ : ℝ}
  {N J j : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {μ : State}



theorem positive_gap :
    PositiveGap γ β L b c C ξ₀ d A R p₀ q H K hq hk hA μ N J := by
  intro hh small mesh V W X x reg sol room wt i p θ η δ S md ord sel early
  let h := b^N
  have start : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr
    (by linarith [p.tx.1])
  obtain ⟨hb,_,endTime⟩ := DotCM.Mix.physical_bounds (p.t-h.toNNReal)
    (Real.toNNReal_pos.mpr hh) p.x
  rw [tsub_add_cancel_of_le start] at endTime
  have inv : Absolute.InverseRead (driver W pointLaw) p.t θ η :=
    Absolute.canonical_read W pointLaw (cell W pointLaw p) p.t hb endTime
  exact Absolute.L56.physical_reading (reg:=reg) (γ:=γ) (μ:=μ) (u:=x) sol md early inv

theorem physical_post :
    Post.{0} γ β L b c C ξ₀ d A R p₀ q H K hq hk hA μ N J :=
  post_of_positive positive_gap

end SHEUnified.PairFive.Separate.Canonical
#check @SHEUnified.PairFive.Separate.Canonical.positive_gap
#print axioms SHEUnified.PairFive.Separate.Canonical.positive_gap
#print axioms SHEUnified.PairFive.Separate.Canonical.physical_post
