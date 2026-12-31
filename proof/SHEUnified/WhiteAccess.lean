import SHEUnified.ZoomInfimum
import Unified.Theory01.WhiteZoomAccess
import Unified.Theory15.UniformOrbit

/-! The short-time estimate is required only on the reference universe. -/
open MeasureTheory ProbabilityTheory Set Unified
open Unified.Local17.Physical Unified.Shift
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess
universe v

theorem white_each {γ : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1)
    (short : Theory01.WhiteShortControl γ) :
    ∀ b ∈ Local18.delays,
      Local17.Physical.zoomAccess (whiteKernel.{v} hg) (powerIndex 2 γ) b := by
  rw [← Theory15.white_universe.{0,v} hg]
  intro b hb
  exact Theory01.white_access_from_short_control hg short hb.1 hb.2

theorem white_reach {γ : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1)
    (short : Theory01.WhiteShortControl γ) :
    Local18.targetReach (whiteKernel.{v} hg)
      (fun b => Local17.Physical.focus b (powerIndex 2 γ) 0) :=
  reachOfAccess (white_each.{v} hg short)

theorem white_infimum {γ b L : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1)
    (short : Theory01.WhiteShortControl γ)
    (hb : b ∈ Ioo (0 : ℝ) (1/16)) (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : FM) (hπ : π ≠ 0) {m : ℕ} (g : Fin m → ℝ → ℝ)
    (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : Fin m → ℝ) (hd : ∀ i, 0 < δ i) :
    0 < ⨅ μ : ↥(Local18.box L),
      ((whiteKernel.{v} hg (1-b).toNNReal μ.val).map
        (Local17.Physical.focus b (powerIndex 2 γ) 0)).real
        {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
          ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} :=
  finiteTestInfimum (white_each.{v} hg short b hb) hL ne π hπ g ht ε he δ hd

end SHEUnified.ZoomAccess
