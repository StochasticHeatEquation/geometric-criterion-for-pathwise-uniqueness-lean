import SHEUnified.ZoomInfimum
import Unified.Theory01.StableThreeSegmentAccess
import Unified.Theory15.UniformOrbit

/-! The comparison of kernels precedes choosing the delay or any starting state. -/
open MeasureTheory ProbabilityTheory Set Unified
open Unified.Local17.Physical Unified.Shift
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess
universe v

theorem jump_each (a : Stable.Index) {γ : ℝ} (hg : 1/a.val ≤ γ ∧ γ < 1) :
    ∀ b ∈ Local18.delays,
      Local17.Physical.zoomAccess (jumpKernel.{v} (b := a) hg) (powerIndex a.val γ) b := by
  rw [← Theory15.jump_universe.{0,v} (b := a) hg]
  intro b hb
  exact Theory01.Control.stable_three_segment_access a hg hb.1 hb.2

theorem jump_reach (a : Stable.Index) {γ : ℝ} (hg : 1/a.val ≤ γ ∧ γ < 1) :
    Local18.targetReach (jumpKernel.{v} (b := a) hg)
      (fun b => Local17.Physical.focus b (powerIndex a.val γ) 0) :=
  reachOfAccess (jump_each.{v} a hg)

theorem jump_infimum (a : Stable.Index) {γ b L : ℝ} (hg : 1/a.val ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0 : ℝ) (1/16)) (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : FM) (hπ : π ≠ 0) {m : ℕ} (g : Fin m → ℝ → ℝ)
    (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : Fin m → ℝ) (hd : ∀ i, 0 < δ i) :
    0 < ⨅ μ : ↥(Local18.box L),
      ((jumpKernel.{v} (b := a) hg (1-b).toNNReal μ.val).map
        (Local17.Physical.focus b (powerIndex a.val γ) 0)).real
        {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
          ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} :=
  finiteTestInfimum (jump_each.{v} a hg b hb) hL ne π hπ g ht ε he δ hd

end SHEUnified.ZoomAccess
