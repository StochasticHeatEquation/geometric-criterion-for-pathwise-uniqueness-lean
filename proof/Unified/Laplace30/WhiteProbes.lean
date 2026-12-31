import Unified.Laplace30.OrderSites
import Unified.Laplace30.GaussianClips
import Unified.Local16.CoefficientGenerator14
import Unified.MildSmoothed
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Local16 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Gaussian Shift.Endpoint
universe u
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T γ δ : ℝ} {b : Strong.Fixed 2}
    {μ : State} {N : Paths.Process Ω} {v : Paths.Field Ω}

/-! An actual site family driven by W has nonnegative coordinates
and measurable terminal coordinates for every nonnegative vector.
The weak equation on the same W determines the terminal limit. -/
variable {S : ℝ≥0} {Y : DualOrder.GridFamily Ω}

theorem grid_probe (hS : 0 < S) (ok : RootAux.Admissible 2 γ)
    (hw : DualOrder.WhiteGrids W b γ S Y)
    (h : ClockRoot.WhiteEquation W b.scheme γ μ N v)
    (tr : ∀ r : ℕ → ℕ, StrictMono r →
      ∃ q : ℕ → ℕ, StrictMono q ∧ TraceAlong P S N v (r ∘ q)) :
    Theory12.DC30.Tests P (DualOrder.gridAt Y S μ) (N S) := by
  have hg : 0 ≤ γ := (by norm_num : (0:ℝ) ≤ 1/2).trans ok.power
  have hg' := ok.sub.le
  have ht := NNReal.coe_pos.mpr hS
  obtain ⟨Z,J,hZ,e⟩ := hw.at_start μ
  rw [e]
  obtain ⟨M,hm,_⟩ := grid_family ht.le b.pos hg hg' hZ
  have hp : ∀ n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ Z n (S:ℝ).toNNReal ω j := by
    intro n
    filter_upwards [site_nonneg (Nat.succ_pos (n+1)) ht.le b.pos hg hg' (hZ n)] with ω hw'
    exact hw' _ le_rfl
  have hl : LocalLine W μ S b.ξ γ (realField v) :=
    local_line_of_clips (real_pred h.choose.predictable) (gaussian_energy h)
      (local_clips ht hg hg' h tr)
  have q : Theory12.DC30.Tests P (Theory12.DC30.atTime Z S) (N (S:ℝ).toNNReal) :=
    fun j => gaussian_pair_weak ht b.pos hg hg' hm hp h.choose (gaussian_energy h)
      hl (Theory12.probe j)
  rw [Real.toNNReal_coe] at q
  exact q

theorem grid_positive (hS : 0 < S) (ok : RootAux.Admissible 2 γ)
    (hw : DualOrder.WhiteGrids W b γ S Y) (k : ℕ) (x : DualOrder.Lattice.Profile)
    (hx : x ∈ DualOrder.Lattice.cone (DualOrder.domain k)) :
    Theory13.DC30.Law P (DualOrder.domain k) S (Y k x) := by
  obtain ⟨μ,Z,J,_,hs,he⟩ := hw k x hx
  rw [he]
  exact (Theory13.DC30.white_cell_data (Nat.succ_pos (k+1))
    (NNReal.coe_pos.mpr hS) b.pos ((by norm_num : (0:ℝ) ≤ 1/2).trans ok.power)
    ok.sub.le hs).1

end Unified.Laplace30.WhiteGrid
